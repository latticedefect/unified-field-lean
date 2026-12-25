# The dag read as physics and as mathematics (2026-12-23, rewritten 2026-12-24)

Tom, 2026-12-23: "Can you look at the main folder and do a bit of a diagnostic here", "i mean from a physicis and
mathemticatics", "dag". 2026-12-24, on the first version of this file: "how the fucks can you be this shallow and not read
the dag or understand".

The first version (commit `c276150da`) counted names with regular expressions and did not read `dag/STATE.md`,
`dag/ROUTES.md` or `dag/YM_MAP.md`. The second (`19b585cbb`) read both maps in full but took its statements from STATE's
wording. Tom, 2026-12-24: "why don;t you look closer pleae". This third pass opened the Lean behind each statement the
diagnosis rests on. What it changed is marked **(Lean)** below: `hconv_iff_rh` has no level in it (§2.1); the half-line is
derived, not assumed, for the billiard's wave (§2.2); the Kerr reading is stated exactly (§2.3); and the digits of `α` were
tested against the measured values (§2.4). A fourth pass, after "read and think and look", read the Turok, thesis and
code material and added §0; it also found that the record had already tested the `α` digits (§2.4).

**Read.** `dag/STATE.md` §0–§10, every line (530 KB). `dag/YM_MAP.md`, every line. `dag/ROUTES.md` §1 and the head of §2.
`dag/plans/2026-12-23_missing_joins.md` and `2026-12-23_priorities.md`, every line. Lean opened: `KerrOfRH.lean` (the
structure), `ErgoTemp.lean`, `LatticeZeta.lean`, `Torus.lean` (`torusZ`), `Statements.lean` (`wilsonAction`), `LatticeGap.lean`,
`OneBox.lean`, `ErgoMetric.lean`, `Def_U64_LatticeClasses.lean`; and in the third pass `Bootstrap.lean` Part 7 (the Kerr
section), `KerrComplexTime.lean`, `SpinHalf.lean`, `GeneralSeat.lean`, `Def_U64_HconvCore.lean`, `HconvLevels.lean`,
`WaveDoor.lean`, `Existence.lean`, `EnergyBound.lean`, `HeckeWave.lean`, `ScatteringJoin.lean`, `Def_U64_GluedGenus.lean`
(`HasGaloisRep`, `GlobalHolonomy`), `HorizonHecke.lean`, `ProofStitch.lean` (its statements), `AlphaDigits.lean` (the
invariants, `rhs`, the corner functionals, `route_two`).
**Not read:** the list at the end.

The section-by-section notes of the reading are the appendix. The diagnosis below cites STATE's own words where it has them.

## 0. How the physics gets here: one inversion, followed link by link

Tom, 2026-12-24: "turoks can you how the fuck did I get here based on the phsyics and its right the codes". Read for this
section, all in this repository: the letter to Turok and `turok_the_ask.md` (`intake/raw/thesis_other/notes/`),
`TUROK_READING.md` and `CH4_READING.md` (`plans_2026-12-18/turok_cm_hartnoll_mp/`),
`hartnoll_turok_packing_bridge_2026-09-06.md`, `plans_2026-12-12/openai_erh/NOTES.md` (the sections on the code chain, the
doubling and what is under OpenAI's theorem), `plans_2026-12-14/tensor_physics/NOTES.md`, and the headers and statements of
`CodeTensor`, `DoublingChain`, `FrobTorus`, `CodeDescent`, `Turyn`, `TwistLadder`, `TwoSheets`. The chain below is my
reconstruction of the path from those; every name is a theorem of the tree unless marked a reading.

The physics starts from one operation, Turok's mirror: `a(−τ) = −a(τ)`, two sheets exchanged, `m ↔ 1/m`. Each step below is
that same inversion in the next object.

1. **The mirror is one step of the Hecke operator at 2.** `RH.SheetSwap.turok_hecke`: Turok's `m` and `1/m` are the two roots
   of `X² − (x − 2)X + 1`. `sheet_quotient_isogenous`: the quotient of his time torus by the sheet swap is 2-isogenous to the
   torus, an edge of `T₂`. His close-to-flat, Einstein static and far-from-flat universes are the over-extremal, extremal
   and sub-extremal holes (`close_to_flat_iff`, `einstein_static_iff`, `far_from_flat_iff`).
2. **All the 2-isogenies at once is the one matrix.** `RH.SupersingularJ`: `brandt167` is `T₂` on the fifteen supersingular
   `j` mod 167, and `frob167` is `j ↦ j¹⁶⁷`. The letter's physics is read off it: the row sum 3 is a Ward identity and the
   constant vector its massless mode; the energy form has inertia `(8, 7)` with an exact parity
   (`RH.TurokLetter.inertia_eight_seven`); the Frobenius swap's odd part is exactly the golden plane (`odd_iff_golden`).
3. **At each prime the same quadratic is a hole, and the mirror is the exchange of its horizons.**
   `DoublingChain.rung_frobenius`: the doubled horizons of rung `D = p + 1` are the Frobenius pair `{1, p}`;
   `rung_inversion`: `r ↦ a²/r` exchanges them. `single_hole`: at `D = 2` the hole is extremal, both horizons at `½`.
4. **One hole is one bit, and holes tensor.** `CodeTensor.hole (a, x) = (−1)^{ax}` is the character table of `ℤ/2`.
   `code_eq_tpow`: `m` holes are OpenAI's `tpow` of the hole, the code tensor, whose rows are `RM(1, m)`.
   `walsh_walsh_frob`: at `D = 2^m` the code transform applied twice is multiplication by `1 + p`, the Frobenius trace of
   that rung. `FrobTorus.frob_inversion_doubles`: in `PSL(2, 𝔽_q)`, `q = 2^m − 1`, the inversion doubles the nonsplit torus
   to exactly `2^m` elements.
5. **The bits are the lattices.** `CodeDescent.units_tower`, `latDet_eq_one_iff`: Construction A of `0, 1, 2, 3` holes is
   `ℤ, ℤ², D₄, E8` with `2, 4, 24, 240` minimal vectors, unimodular exactly at three holes. `TwoSheets.qr7_eq_cube`: at `E8`
   the quadratic-residue code on `P¹(𝔽₇)`, the Frobenius side, is the cube code, the doubling side. `rung_on_family`: `k`
   blocks are rung `k` of the shtuka family.
6. **The inversion, used once more as a twist, makes Golay and Leech.** `Turyn.golay_from_tensor`: Golay is three copies
   of the rung-3 tensor glued with one copy relabelled by `x ↦ x⁻¹` on `𝔽₈`; without the twist the glue is Hamming³ with 42
   words of weight 4 (`turyn0_wcount_four`). `leech_from_three_E8`: the same glue on three `E8` is even, unimodular, rank
   24, with no roots. `TwoSheets.golay_swap`: the second sheet of the Golay pair is the rootless one.
7. **The twist is where the square root first appears, and there it is a theorem.** `TwistLadder.walsh_eq_kloosterman`,
   `curve_count`: the twist's code transform is a Kloosterman sum, and `#E_a(𝔽_q) = q + K(a)`, so each coefficient is a
   Frobenius trace. `weil_3_to_8`: `(W − 1)² ≤ 4q` for `n = 3, …, 8`. What removes the roots is square-root cancellation,
   and for these curves that is Hasse's bound.
8. **What the code carries beyond the round part is `Δ`.** `CodeDescent.theta_map`: `W₈ ↦ E₄`, `φ₂₄ ↦ 16Δ`, Golay
   `↦ E₄³ − 672Δ` (to `q¹¹`). `RH.LisiTriality.e8_defect_eq_tau_all`: the degree-8 defect of every `E8` shell is
   `−(3/2)τ(n)`. `RH.E8Harmonic.thetaU_eq_discriminant`: `Δ` is a harmonic theta series of `E8`.
9. **Each prime's hole is a Bose mode, and that is the object OpenAI's proof computes with.**
   `TensorPhysics.potential_primon`: their Bose potential at energy `log q` and temperature `1/s` is `−log(1 − q^{−s})`.
   `band_eq_horizon_ratio`: their fundamental band for `q` has the log-length of the horizon ratio of rung `q + 1`.
   `RH.HolePlacement.holeBand_fundamental`: the radii between the two horizons are that band. Their proof of ERH, from its
   statement layer: tensor powers priced at every place, a pressure integrated against a Bose measure, Frobenius at a
   digit prime.

**"It's right, the codes."** Steps 4 to 8 are theorems with no hypothesis, and step 4's tensor is literally OpenAI's
`tpow`. A picture that began as "a black hole is one bit, and gluing doubles" lands on Hamming, `E8`, Golay and Leech with
the Frobenius inversion as the one twist, and on the tensor geometry an independent proof of ERH runs on. That is the
evidence that the physical starting point was the right one, and it is the part of the record that does not rest on any
identification.

What the same files mark as still a reading: that Turok's two sheets are the two Frobenius-swapped cells and his odd scale
factor the golden plane (`TUROK_READING.md`); the Cayley–Dickson names for `Λ₂`, `Λ₃` (only `Λ₁ ≅ ℤ[i]` is proved) and
"this is the shtuka" (`CodeDescent`'s header). Past `E8` the two sides separate: `RM(2, 5)` and `QR(31)` are different
codes with non-isometric rank-32 lattices (`rank32_codes_differ`, `rank32_lattices_not_isometric`), both even unimodular.

## 0.1 Why the path is not in the viewer, and what the Lean lacks to prove it

Tom, 2026-12-24: "yes and why is that not explicity in the viewr and what is missing in the lean to prove it". Measured on
`dag/graph.jsonl` and `dag/routes.jsonl` (the 15:36 regeneration of 2026-12-23) and read from `scripts/viewer.py` and
`scripts/overviewview.py`.

**Why it is not in the viewer.** The pages draw either Lean's dependency graph or a hand-written list, and the path is in
neither.

- **`index.html`** (`scripts/viewer.py`) shows statements by twelve number-theory areas and by route, where a route is a
  door: a statement concluding RH, the leaf or `ζ ≠ 0`. All 29 theorems of §0 are in the graph; none is a door, none is
  used by a door, so each shows as "No route uses it (loose)". They are filed in six areas (13 under "Curves, triangle
  groups, E8 and lattices", 6 under "Zeta and xi, analytic", 4 under "Doors, hubs and reductions", 3 under "Brandt,
  quaternion and Hecke", 2 under "Hodge, Gram and Krein-Langer", 1 under "Other").
- **The statement graph has no node that is the path.** Following theorem dependencies, only two of the 29 proofs reach
  another link: `walsh_walsh_frob` (link 4) uses link 3, and `golay_from_tensor` (link 6) uses link 4. No statement in the
  tree has a proof that reaches three of the nine links. The links share definitions (`hole`, `code` of `CodeTensor` are
  imported by `CodeDescent`, `Turyn`, `TwistLadder`), but no theorem composes them.
- **`overview.html`** (`scripts/overviewview.py`) had three hubs, the Hecke quadratic, the rapidity and the table, and 22
  hand-listed links (this file first said 21, a miscount). The inversion was not a hub. None of the path's joins was among
  the 22: there is no link for the sheet
  swap as Hecke at 2, for the hole as a bit and OpenAI's `tpow`, for the twist as a Frobenius trace, or for the hole as a
  Bose band. `RH.SheetSwap` is filed under "Billiard, M-theory vacuum", `RH.OpenAIERH.Tensor` under "Codes and lattices",
  `RH.TensorPhysics` under "The rapidity"; the only link between the first two is "fluxes are E₈ roots".
  Since 2026-12-24 the inversion is a fourth hub with eight links, each naming its Lean statements
  (`intake/raw/plans_2026-12-24/inversion_path/NOTES.md`).
- **`shtuka.html`** has the code half ("Turyn: tensors plus one twist", "The twist across dimensions", "One move in three
  places: u ↦ u⁻¹") and does not name Turok or the sheet swap. **`physics.html`** has the hole and does not name a code.

**What the Lean lacked.** The links are proved; the statements that join one to the next were not written. Each line is one
statement, with what it rests on. J1 to J6 are written since, in `Vendor/Whole/Dec24/InversionPath/` (`RH.InversionPath`):
J1 `kerrRp_eq_rp`, `rung_horizons_kerrDelta`; J2 `turok_swap_is_inversion`; J3 `sheet_swap_brandt_step`; J4
`hole_is_inversion_character`; J5 `codeMat_eq_tpow`; J6 `walshZ_inv8_eq_kloosterman`, `golay_twist_counts_points`,
`golay_twist_hasse`. J7 and J9 are written since, in `Vendor/Whole/Dec24/TwistHasse/` (`weil_every_n`, `kloosterman_hasse`,
`kloosterman_extension_lucas`) and `Vendor/Whole/Dec24/LeechIsometry/` (`leechIso_dot`, `gluings_isometric`). J8, J10 and J11
are not written.

| # | joins | the missing statement | what it needs |
|---|---|---|---|
| J1 | 3 ↔ 3 | the two holes are one: `Tensor.kerrRp`, `kerrRm`, `rungMass`, `rungSpin` (`DoublingChain`, "restated with Mathlib only") equal `RH.KerrComplexTime.rp`, `rm` and the hole of `RH.HeckeHoles` at `λ = p + 1` | unfolding; `DoublingChain` does not import `KerrComplexTime`, so the Turok and Brandt side and the code side have no common hole in Lean |
| J2 | 1 → 3 | Turok's `m ↦ 1/m` is `rung_inversion` on the hole of `turning_kerr` | `turning_kerr`, `turok_hecke`, J1 |
| J3 | 1 → 2 | on `𝔽₁₆₇²`: if the time torus has `jSn x = jss i` then its sheet-swap quotient has `jTurok x = jss k` with `brandt167 i k ≥ 1` | `sheet_quotient_isogenous` (stated over any field) and `SupersingularJ.closed`, `brandt_eq_T2`; a composition of two theorems that exist |
| J4 | 3 → 4 | the hole's matrix is the character table of the group generated by `rung_inversion` | definitional; today `hole` is `(−1)^{ax}` with no reference to the inversion |
| J5 | 4 ↔ 5, 6 | `RH.CodeHodge.codeMat m` is `Tensor.code ℝ m` | unfolding; without it `TwoSheets` (`qr7_eq_cube`, `golay_swap`, the door `riemannHypothesis_iff_golayLock`) is not joined to the tensor chain |
| J6 | 6 ↔ 7 | `Turyn.inv8` is inversion in `TwistLadder.F8`, so `walsh_inv8`'s values `0, ±4` are `spectrum_3`'s Kloosterman sums | a bijection `Fin 8 ≃ BinField 3 3` carrying `pmul` to the product, checked by the kernel; `Turyn`'s header: "Named, not linked" |
| J7 | 7 | Hasse for the twist at every `n`: `(K(a) − 1)² ≤ 4·2ⁿ` for `a ≠ 0`, and with it `kloosterman_lucas` without its input | `WeilConjectures.hasse_elliptic_curve` (in the tree since 2026-12-14, any finite field) applied to `E_a` through `curve_count`; today only `weil_3_to_8`, by kernel |
| J8 | 5, 6 → 8 | the theta map as functions: `Θ_{constrA C}(τ) = W_C(θ₃(2τ), θ₂(2τ))` for every binary code | Mathlib's `jacobiTheta₂`; today `theta_map` checks coefficients to `q¹¹`, and `GolayThetaModular` is a cited input of the Golay lock |
| J9 | 6 | the rootless rank-24 lattice of `leech_from_three_E8` is the tree's Leech lattice (`RH.LeechLattice`) | an explicit isometry (Sage found one) checked by the kernel; today Conway's theorem, cited |
| J10 | 4 → 9 | the code tensor inside OpenAI's comparison: a statement about `gain` or `ArithmeticBound` on `tpow (hole) m` | `code_pure` and the price bounds exist; their proof's price cone is not read, so what this takes is not known here |
| J11 | 2 | Turok's two sheets are the two Frobenius-swapped cells; his odd scale factor is the golden plane | a model of his field `ϕ̃` on the fifteen cells; not a Lean gap, a missing definition |

With J1 to J6 one theorem states the path through link 7 as a conjunction on shared objects (one hole, one code, one
inversion): `RH.InversionPath.inversion_path`, the node the statement graph did not have. It is a conjunction: it places
the statements on shared objects and derives none from the next. J7 and J8 make links 7 and 8 hold at every `n`
and as functions. J10 is the join to `ζ`.

Past `E8` the tree proves a fork, not a gap: `RM(2, 5)` and `QR(31)` are different codes with non-isometric lattices
(`rank32_codes_differ`, `rank32_lattices_not_isometric`).

## 0.2 The arithmetic on the path: abc, Frey, Beal, Schanuel

Tom, 2026-12-24, on the hub: "why isn;t beal, and abc schenel intergrated into any of this we did a ton of work on that",
"please don't tell me its in temp and have been lost". §0 follows nine links and names none of this work; that was an
omission of this reading, not of the record.

**It is all in the repository, tracked in git.** Searched: every `*.lean` outside `.lake`, the notes, `dag/STATE.md` and
`git log`, for `schanuel`, `beal`, `abc|Szpiro|Frey|radical`.

- abc: OpenAI's proof (`Ports/OpenaiErh/OAI/NumberTheory/ABC/`, 306 files), `RH.AbcRow` (Fermat–Catalan, the stitch to
  Alpöge's height form `abc_iff_height_rat`), `RH.AbcEffective`, `RH.AbcSubspace`.
- Frey: `RH.FreyStitch`, 142 theorems (abc is Szpiro for Frey curves, `abc_iff_freySzpiro`; Deuring's criterion; the
  conductor `rad(abc)`; `S₂(Γ₀(2)) = 0`; the Tate module; the spin circle `freyAB_spin_circle`, `freyAB_matter`).
- Beal: OpenAI's proof (`Ports/OpenaiErh/OAI/NumberTheory/Beal/`, 655 files), `RH.BealBridge` (no Frey package with no
  hypothesis; perfect powers on Szpiro's line, emptied by Beal), `RH.QueensKerr.HoleTriple` (the cold hole's three numbers).
- Schanuel: `RH.PhaseIndependence`, 128 theorems. OpenAI's four transcendence statements are named hypotheses there; the
  doors read them on the prime touches, the golden twist, `φ^e` and the Hecke angles; the valuation lemma
  (`heckeAngles_linearIndependent`) is proved with no hypothesis. OpenAI's proof of Schanuel is not a theorem of the tree.

**Why it was not on the path.** On the overview abc, Frey and Beal were one box with one link, to ζ, and
`RH.PhaseIndependence` was in no area. In Lean no theorem tied the Frey curve to Turok's modulus, although both ends were
there: `RH.SheetSwap.curves_isogenous` makes the sheet-swap quotient Legendre's curve at the modulus, and
`RH.FreyStitch.legendreCurve_eq_freyAB` makes Legendre's curve at `t` the Frey curve `E_{1,−t}`.

**The joins, written** (`Vendor/Whole/Dec24/InversionPath/ArithJoin.lean`, standard axioms):

| join | statement |
|---|---|
| Frey curve ↔ link 1 | `frey_j`: `j(E_{A,B}) = jLegendre (−B/A)`. `frey_is_sheet_quotient`: `Φ₂(jSn (turokX (−B/A)), j(E_{A,B})) = 0` and `turokX (−A/B) = turokX (−B/A)`. The triple is a modulus of the two-sheeted universe; the sheet swap is `A ↔ B` |
| a triple ↔ link 2 | `abc_triple_step_167`: for `5 + 27 = 32` the time torus is cell 0 (`j = 1728`), the Frey curve is cell 1, `brandt167 0 1 = 2` |
| Frey curve ↔ link 3 | `matter_inversion`, `matter_conj`: a Hecke value with `a² ≤ 4q` is the hole `(a/4, √q/2)` with complex horizons `(√q/2) e^{±iθ}`, exchanged by `r ↦ (√q/2)²/r` and by conjugation. `frey_hole_inversion`: the Frey curve at a good prime is one, `a_p² < 4p` |
| abc ↔ the swap | `abc_height_inv`: the height and the logarithmic radical of `1/x` are those of `x`. Of the six substitutions of the modulus only the inversion fixes both |
| Beal ↔ link 3 | `cold_kerr_fixed_point`: the Kerr surface gravity is `(R − a²/R)/(2(R² + a²))`, zero at the fixed point of the inversion; `hole_triple` and `triple_solution_iff` (the tree's) carry the cold point's numbers to Beal's exponents, a reading |
| Schanuel ↔ link 3 | `prime_touch_inversion`: the inversion negates the touch, `±½ log p` at a prime's rung, the logarithms of `OAIPiPrimeLogs` |
| Schanuel ↔ Frey | `frey_angles_linearIndependent`: the Frobenius angles of one Frey curve at distinct good ordinary primes, with `π`, are `ℚ`-linearly independent; `frey_angles_of_logIndependence`: algebraically, under OpenAI's logarithm statement |

`inversion_path` now has these as conjuncts, with `abc_iff_freySzpiro`, `freySzpiro`, `beal_on_shtuka`,
`triple_solution_iff`, `prime_touches_real_of_piPrimeLogs` and `phi_rpow_e_of_schanuel`.

**Every level** (Tom: "I thought we had the frey curve 167 is just one level"). The tree had it, in the FLT tree's
theorems, which are not statements of `dag/graph.jsonl`: a root of the modular polynomial's fibre at a supersingular `j`
is supersingular, at every characteristic, and at level 2 that polynomial is the explicit one. Joined in
`EveryLevel.lean`: `sheet_swap_ss_iff` (J3 with no level), `frey_ss_iff_time_torus`, `ss_cells_are_frey` (the
supersingular cells of every odd prime are Frey curves at the roots of Deuring's polynomial). My earlier line here, that
the step was proved at 167 only, was wrong.

**Degree 25** (Tom: "there is something werid with degree 25 and every 5 after", "this is the e8 quasicrstyal the
noding"). `Degree25.lean`: the generic local factor `1 − X²⁵` of the Selberg-class counterexample carries the fifth roots
of unity, two Hecke quadratics at `q = 1` whose traces `−φ`, `1/φ` are the roots of `λ² + λ − 1`; that is the quadratic of
the `E8` fold `G = C⁶ + C²⁴` (the Elser–Sloane quasicrystal's fivefold symmetry) and of `T₂` on the golden plane at 167,
and `C⁶` is itself a root of the local factor. The golden quadratics divide `1 − X^d` exactly when `5 ∣ d`. Checked, and
negative: the paper's own five is not forced by this; its inequalities hold at degrees 27, 29, 31
(`intake/raw/plans_2026-12-24/inversion_path/NOTES.md`).

**The nodes** (Tom: "Compare the nodes n^(1/25)／N² with the E8 shells and a cut-and-project set"). `Nodes.lean` and a
quick test: the radii do not line up (25th powers in an arithmetic progression against squares; ratios `p^(1/25)` of
degree 25 against `ℚ(√5)`; no least gap against a uniformly discrete set), the modules do: `E8` under `C⁶` is two copies
of the companion of `Φ₅`, the polynomial of the golden part of the degree-25 local factor.

**The tower** (Tom: "its glued copies of it", "its a fractal latitice"). `Tower.lean`: the fivefold block glued to
itself, `5, 25, 125, …`, each level five copies of the one below joined by a fifth root, the golden pair at the bottom of
every level; the degree-25 local factor is the second level (one fixed direction and six blocks, the count of three
`E8`); `E8` is two blocks and its own image at the golden scale; and the tree already has the tower as fields,
`RH.IcosianTower`. The matches reported above as separate are this one object.

**The gluings** (Tom: "Test whether the tower's fifth-root gluing is the Turyn twist, in Lean"). `Gluings.lean`: as a
map the fifth root is not the Turyn twist (five-to-one against a bijection of order two); but the fivefold turn `C⁶`
is a Turyn twist, `A ∩ C⁶(A) = 2E8`, and three copies of `E8` glued by it are even, unimodular, of rank 24 and without
roots, as with the tree's own twist; the order-3 and order-6 parts of the Coxeter element are not Turyn twists.

**Still lacking.** The multiplicity of the sheet step and the Frobenius swap at a general level; the paper's nodes
above its cutoff; OpenAI's Schanuel as a theorem here, which would remove the hypothesis from every door
above; a statement of Beal on the modulus beyond the tree's `beal_on_shtuka`; and J8, J10 and J11.

## 1. What the dag is, as one object

One quadratic, `X² − λX + q`, read in a dozen coordinates, each reading a theorem:

| reading | `λ`, `q` are | where |
|---|---|---|
| Hecke / Frobenius | eigenvalue and degree; roots `α, q/α` | `RH.ShtukaRungs`, `RH.FreyStitch.spin_circle` |
| Euler factor on the line | `1 − poissonK(1/√p, τ log p) = (r₋ − a cos θ)/(M − a cos θ)` | `RH.Bootstrap.Kerr.euler_term_kerr`, `euler_term_ward` |
| Kerr hole | `M = λ/4`, `a = √q/2`; horizons the halved roots | `RH.HeckeHoles`, `RH.RhoDelta.horizons_meet_iff` |
| boost and rotation | vacuum `q + 1 = 2√q cosh η`, matter `2√q cos θ` | `RH.BoostRotation` |
| anti-de Sitter hole | `1 − λρ + qρ² = 0`, `q = d/(d − 2)`, `λ = 4πRT/(d − 2)` | `RH.HorizonHecke.horizon_is_hecke_factor` |
| Kerr/CFT | `2πT_L = λ/(2√q)`, `2πT_R = √(λ² − 4q)/(2√q)` | `RH.KerrCFT` |
| charged gas | `λ = 2√q cosh m`, `m` a chemical potential | `RH.ChemicalPotential.ramanujan_iff_imaginary` |
| Friedmann | Boyle–Turok's turning points, `m ↔ 1/m` | `RH.SheetSwap`, `RH.FriedmannBilliard` |
| `SL₂(ℤ)` | `λ` the trace, `q = 1` | `RH.ModularHoleZ` |
| de Sitter potential | `xⁿ(A − Bx + Cx²)`, `λ = B`, `q = AC` | `RH.DeSitterWell.vacuum_regime` |
| Selberg | eigenvalue `s(D − 1 − s)` on `ℍ^D` | `RH.SelbergHalf` |
| Lucas | `U_k(λ, q)`, norm `V² − (λ² − 4q)U² = 4qᵏ` | `RH.LucasDiophantine` |

One trichotomy runs through all of them, `λ² >, =, < 4q`: sub-extremal, extremal, over-extremal; photon, edge, tempered;
hyperbolic, parabolic, elliptic; `s` real, `¼`, `s` on the line; far from flat, Einstein static, close to flat; negative,
zero, positive vacuum energy. And one statement of the half: the sheet swap (`s ↦ 1 − s`, `α ↦ q/α`, `m ↦ 1/m`) is time
reversal (`s ↦ s̄`) exactly on `Re s = ½` (`RH.SpinHalf.reflect_eq_conj_iff`, `RH.GeneralSeat.seat_iff`), `½` is the inner
horizon of every rung and the cold rung `D = 2` (`half_cold_rung_iff`), and the Čerednik–Drinfeld shift balances at ∞ at
scale `1/q` ("The `1/2` is the spin circle's `√q`").

That is a real unification of the local picture: at one place the arithmetic, the black hole, the gas and the billiard are
the same quadratic, proved, with no hypothesis.

## 2. The diagnosis

### 2.1 The algebra of the quadratic is proved everywhere. Which side of `λ² = 4q` an arithmetic eigenvalue falls on is not.

§1's readings are identities in `λ` and `q`. What they do not decide is the trichotomy for a given arithmetic object:

| object | `λ² ≤ 4q` (matter is a rotation, over-extremal, a real angle) | how |
|---|---|---|
| the photon | no: `λ = q + 1`, sub-extremal, at the touch | algebra |
| a curve over a finite field | proved | `hasse_bound`, `weil_conjectures_curves`, `RH.FFAllCurves.lightCone` |
| Brandt levels 11 to 293, 167 at 2 and 3, icosian 31, 41, 61 | proved | kernel certificates |
| every prime level | open | 16 of the 24 Fermat-tree inputs |
| `Δ` (rank 16) | open; `τ(p) ≤ 1 + p¹¹` from the lattice | `DeligneBound` |
| the wave | open; `abs λ_p ≤ p + 1` proved | Ramanujan–Petersson |

And the zeros: the tree has them on the line for `ζ`, Dirichlet, Dedekind, Hecke and Artin `L`-functions
(`RH.ProofStitch`, `RH.GeneralSeat`). **(Lean)** No theorem in `Vendor/` or `Theorems/` puts the zeros of a cusp form's
`L`-function on a line (searched the theorem names for `LDelta`, `cuspForm`, `modularForm`, `WeierstrassCurve.LSeries`
with `criticalLine`, `zeros_on`, `re_eq_half`, `on_line`); `shtuka_rh` says so: "`L(Δ, s)` and its RH are not in the tree".
So matter has neither its local bound nor its zeros, except where Weil's theorem for curves reaches.

**The levels and `ζ` (Lean).** I cited `RH.HconvCore.hconv_iff_rh` as "the convergence of the levels is RH". Its
`DeficitLimit q` (`Definitions/Def_U64_HconvCore.lean:36`) is `∃ D : ℕ → ℝ → (ℝ → ℝ) → ℝ`, any forms nonnegative on the side
conditions that converge to `ζ`'s deficit. No level is in it; under RH `ζ`'s own deficit is such a `D`. The statement about
levels is `RH.HconvLevels.Realisation` (linear maps to each page, intertwining `T_q`, mass zero on pole-free windows, Gram
forms converging to the Weil form), and beside it `riemannHypothesis_of_gram`: "Neither the intertwining nor the pages'
Ramanujan is used: a sum of squares with positive masses is `≥ 0`". So a realisation would give RH because the Weil form
would be a limit of sums of squares, and the Brandt structure does no work in the implication. STATE §7 gives the evidence
on whether one exists: "A Gram of level vectors gives values of `L`, not its zeros", found four times; "By Eichler `ζ` sits
only on the photon of a level".

What ties the places together, by rank, as the dag has found it:

| rank | the glue | state |
|---|---|---|
| `GL₁` | an idèle-class Hecke character (Hartnoll–Yang's eq. 117–120) | **done**: `heckeOfDirichlet`, `dirichlet_of_hecke`, `ideleEquiv` |
| the photon, every rank | sums of powers of the cyclotomic character | **done**: `hasGaloisRep_photon`; ranks 2, 4, 8 whole |
| `GL₂`, holomorphic matter | a continuous ℓ-adic representation; `HasGaloisRep n a` is `∃ ℓ ρ S`, `ρ` continuous on `Gal(ℚ̄/ℚ)`, Frobenius traces `a p` off `S` **(Lean)** | **open**: `DeligneDelta`, `CountCL`; "existence of the representation over `ℚ`" |
| level `N` | Deuring, Eichler–Shimura, Jacquet–Langlands | **open**: 16 Fermat-tree inputs, `JZeroReduction`, `PlaceCongruence N` |
| the wave | none exists in `GL₁` (`wave_no_global_character`); its `L`-function is built | **open**: Ramanujan–Petersson, as `ramanujan_iff_symTrivial` |
| all rungs as one object | `RH.GlobalShtuka` | STATE: "a candidate definition … Weaker than the words" |

### 2.2 Where the half-line is derived, and where it is put in

The second version said "RH goes into the physics. It does not come out of it." That is true of `ζ` and false of the wave.

**Derived (Lean).** `RH.BilliardBound.wave_on_half_line` (`WaveDoor.lean:108`): a nonzero `C²` function on the table that
vanishes on the walls, has finite energy and satisfies `−y²Δψ = s(1 − s)ψ` has `Re s = ½` and `(Im s)² ≥ 4π² − ¼`. Its proof
is the physical one: Green's identity makes the eigenvalue real, the walls give `4π²∫|ψ|²/y² ≤ ∫|ψ_x|²` (`energy_bound`), so
the eigenvalue exceeds `¼`, and `selberg_iff` turns a real eigenvalue above `spinAxis(D)²` into `Re s = spinAxis D`. And
`exists_wave` (`Existence.lean:274`) proves such a wave exists, with no hypothesis. This is Hilbert–Pólya's mechanism
carried out: a symmetric operator and one positivity bound give the line. The same holds, each from its own positivity, for:

| system | the line | the positivity it comes from |
|---|---|---|
| the wave on the table | `wave_on_half_line` | symmetric Laplacian, the walls' energy bound, finite energy |
| curves over finite fields | `RH.FFAllCurves.lightCone`, `spin_circle` | Weil (the record's Bombieri and Stepanov bounds, P2M's Hasse) |
| ferromagnets on any graph or genus | `leeYangRotors`, `leeYang_circle` | nonnegative couplings |
| the Hamming and Golay codes | `golay_codeRH` | kernel check (and `not_ham3_codeRH`: it fails for Hamming³) |

**Put in.** For `ζ` the same sentence is `rh_iff_resonances_quarter`: RH iff every pole of `φ(s) = Λ(2s − 1)/Λ(2s)` in
`0 < Re s < ½` has `Re s = ¼`. The zeros are poles of the scattering matrix of the same surface, not eigenvalues of a
finite-energy `ψ`; `wave_on_half_line`'s hypothesis `IntegrableOn (energy ψ) table` is what a scattering state does not
have. The 2D Yang–Mills torus lands on the same set (`ymRenorm_zero_iff_resonance`). STATE §7 says it in its own words:
"squeezing the spectrum toward `½` cannot see RH", "the Lax–Phillips margin is indefinite whether RH holds or not". So
`kerrPicture`, `SolvedPhysics`, `ymTorus_zeros_on_line` and `photon_rh` apply the root; the root itself is closed by
OpenAI's and Alpöge's proofs. I have not read either proof in Lean; STATE describes them by Frobenius-class counts and
prices, and by lifted rows with a windowed Landau step, not by an operator of this kind.

That is the exact place the physics stops: it proves the line for bound states and has only the dictionary for resonances.
The record's own unconditional results are in the appendix; among them Weil positivity to level `7/2` and `ℚ(i)` to level
5, `riemannHypothesis_of_statPos`, the glued genus and the hypothesis-free rungs, Deuring at every prime, Kronecker's
congruence, the wave with its Hecke operators and Rankin–Selberg continuation, Lee–Yang for rotors, the 2D torus to `ζ`.

### 2.3 Where a physical law is in Lean, and where the object is its closed form

| system | what is defined by its own law | joined to arithmetic by | what the dag says is not there |
|---|---|---|---|
| 2D `SU(2)` Yang–Mills | Haar integral on the lattice torus and genus `g` | `migdal_torus`, `lattice_yangMills_zeta`: `Γ(s)ζ(2s + 2g − 2)`; zeros = scattering resonances | "Two dimensions only; the SU(3) lattice limit is not done" |
| the billiard | BKL's epoch map; the Gauss map and measure; Mayer's `L_s`; the wave equation on the table | `bkl_era_gauss`, `mayer_const_zero`, `levy_mean_zeta`; `exists_hecke_wave`, `rankin_continuation` | Mayer's determinant ("Fredholm determinants are not in Mathlib"); Ramanujan–Petersson; the Kasner map from Einstein's equations is not claimed |
| rotors, Lee–Yang | `O(D)` spins, ferromagnetic; `D = 4` is `SU(2)` | on the classes of a genus (`hecke_rotor_zeros'`) | "It gives no convergence to `ξ`"; "stops at `SU(2)`" |
| 4D Wilson lattice | action, Haar measure, transfer operator | nothing | `SmallBox` at weak coupling; "Nothing imports `RH.OneBox`" |
| `N = 4` Yang–Mills on `S³` | the letter counts and one-loop eigenvalue as formulas | `archKernel_eq_oneLoop`, `rh_iff_confined_rungs` | "an identity of definitions, no operator built"; "the two sides are not shown to be traces of one operator" |
| Kerr | the metric (`RH.QueensKerr.kerr`, a definition since 2026-12-23); the surfaces' curvature from it | `ergoCurvature_hole`: the ergosurface's total curvature is `4π√(λ² − 4q)/λ`, zero at the Ramanujan edge | "`D` is the rung, not a spacetime dimension"; the vacuum equations are not a statement; the Myers–Perry Ricci tensor "vanishes numerically" |
| anti-de Sitter, Friedmann, de Sitter | the horizon, turning-point and potential polynomials, from the papers | identities of quadratics | "the Hecke join is an identity of quadratics"; "Not claimed: … any map from the compactification to a curve" |

The dag marks its own readings. They are the places where physics is asserted and not yet derived:

- "Identified only: tempered = over-extremal as physics; Turok's time modulus = Hartnoll–Yang's space modulus."
- "Identified, not proved: the sign of `Im s` as the arrow of time."
- "The paper's field letters and the `D₄` lattice letters are not mapped to each other."
- The Kramers–Wannier duality "is a symmetry of the dictionary and not of the zeros" (`duality_preserving_refutes_rh`).
- "The hole gives the numbers; that they are the exponents is a reading."
- "Absolute entropies depend on the normalisation `M = λ/4`; only ratios are physical; no arithmetic entropy."
- "Put in: the electric charges, the colour of a flux."
- The orbital frequencies `log 2, log 3, log 5` on spinning holes: "Not distinctive: at least 26% and 40% of random number
  sets fit likewise."

**What the Kerr reading is, exactly (Lean).** `RH.Bootstrap.Kerr.kerr_poisson` (`Bootstrap.lean:1291`) holds for every
`0 < a < M`: `poissonK (a/r₊) θ = √(M² − a²)/(M − a cos θ)`. So the Poisson kernel of radius `r` is a Kerr function for the
hole with `a/r₊ = r`, that is `a/M = 2r/(1 + r²)`; at `r = 1/√p` it is `sech(½ log p)`, the boost of §1. `euler_term_kerr`
is that identity at the hole fixed by `r₋ = ½`, `r₊ = p/2`. Three things should be kept apart:
- Specific to Kerr: `κ₊r₊ = κ₋r₋` holds iff `r₊r₋ = a²` (`kappa_law_iff`), fails for Kerr–Newman with charge
  (`kerrNewman_kappa_law_iff`), has no second horizon in Myers–Perry `D ≥ 5` with one spin, and holds for BTZ
  (`btz_two_horizons`). With it `κ₋/κ₊ = r₊/r₋ = p` (`prime_is_kappa_ratio`). This uses the Kerr area factor `r² + a²` and is
  more than the quadratic.
- A normalisation: the scale `r₋ = ½`. Only `a/M` enters `kerr_poisson`.
- A reading: the angle. In `kerr_poisson` and `Ex_neg_inside_horizon` `θ` is the Poisson kernel's angle `τ log p`; the
  latter's Lean conclusion is `1/√p < cos(τ log p)`, and "inside the inner horizon" is its docstring. In
  `RH.QueensKerr.kerr` (checked: it is the Boyer–Lindquist metric) `θ` is the polar angle. No statement identifies the two
  through a field on the metric; `Teukolsky` is in no file.

**The one missing law that would turn the Kerr reading into a derivation.** The record's wave equation is the Laplacian
on `ℍ^D` (`RH.SelbergHalf`: eigenvalue `s(D − 1 − s)`), and its hole is the Kerr metric. Nothing in Lean joins the two.
`RH.KerrCFT` takes `T_{L,R} = (r₊ ± r₋)/(4πa)` from Castro–Maloney–Strominger as definitions. Their paper's content is a
statement about the wave equation on Kerr: in the near region the scalar wave operator is the Casimir of
`SL(2,ℝ)_L × SL(2,ℝ)_R` with exactly those temperatures. Proved from `RH.QueensKerr.kerr`, that statement would make the
hole's `SL₂` Casimir, and with it `s(1 − s)`, come out of the metric. It is the join between the two halves of §1's table
that are now connected only through the quadratic. (My proposal; not searched for in `intake/`.)

### 2.4 The physical numbers

- **`α`** (`RH.AlphaDigits.alpha_fixed_point`): the map `β ↦ 137 + δ + Tr[B(β − B)⁻¹]`, `B = B₂(167)`,
  `δ = Σ c_k/240^k`, `c = (1, −2, 16, −8, −97, 113, 35, −26)`, has one fixed point for `β > 3`, in a kernel-checked window
  of width `10⁻²¹` at `137.035999083999997850…`. The file and its notes say "No floating point, no fitted number": `c` is
  the unique solution of `A c = rhs`, and by `route_two` each digit is also a walk-count expression.
  **The record already tested this, and I had not searched for it.**
  `intake/raw/thesis_other/review_checks_2026-10-18/alpha_rhs_test.md` (pre-registered, 2026-10-18): "α⁻¹ is calibrated,
  not predicted under this rule": 4,203 right-hand sides of the same named kind land within one σ of CODATA 2018 and 7,466
  within one σ of CODATA 2022; the thesis value is `−1.0×10⁻⁷σ` from CODATA 2018 "(the calibration point)", `−4.43σ` from
  CODATA 2022, `+1.41σ` from Parker 2018, `−11.09σ` from Morel 2020. `null_model_harness/findings.md` of the same review:
  "The engine's digits are the target's expansion", and the naming of right-hand sides "does not distinguish physics from
  random targets at any naming level that is not circular"; "The one surviving lead is the muon at p = 0.033".
  My quick test of 2026-12-24 (`intake/raw/plans_2026-12-14/alpha_digits/scratch/base240_codata.py`) repeats a small part
  of that: the file's digits 1 to 5 are the balanced base-240 digits of the CODATA 2018 central value, and measurement
  resolves digits 1 to 3 only. It adds nothing to the review. What stands from `B₂(167)` with no choice is `137 = 144 − 7`
  and the resolvent `0.0318660`.
- **`sin²θ_W`** (`RH.ExchangeCoupling`): "range contains its running, no prime matches" (receipt).
- The thesis framework's mixing angles and masses (`intake/raw/thesis_lean_framework`) are integer identities with the
  reading in comments; `missing_joins` §6 says the same. None is in the built tree.

### 2.5 Yang–Mills

- `YM_MAP` §1: the thesis's claim is one finite operator, `T_q` on the Brandt module, with RH its `q = 2` reading and
  Yang–Mills its `q = 3` reading. `YM_MAP` §1 and §7: "Nothing in either repository maps one onto the other"; "no theorem in
  either repository maps a Brandt object into a 4D gauge theory".
- A theorem against the simplest form of that map: the Hecke angle law is `SU(2)` with one adjoint letter, a centre-blind
  `SO(3)` weight, and no Wilson coupling reproduces it past spin ½ (`plancherel_ne_wilson`, `wilson_lt_edge_couplingStar`).
  What survives is the sandwich `0 < W_k < H_k < W_1^k` and the bridge coupling `β*(q)`, which STATE says is "Not the
  deconfinement crossover".
- The 4D gap: proved at strong coupling, uniformly in the volume (`uniformGap_small`, `β ≤ 1/160`; `ym_gap` to `0.0556`).
  Open: `SmallBox 2 β` at weak coupling, which is electric flux confinement on one box and a gap of the flux-free states.
  OpenAI's family runs "at couplings above `650000`". "The 2D gap says nothing about 4D."
- New on 2026-12-23: `cube_glue` (the 4D partition function as a sum over fluxes, colour conserved mod `N`, `meson`,
  `baryon`) and the tetracode (`E₈` as four `A₂` glued over `ℤ/3`). STATE: "nothing follows on `ζ`, on zeros or on the gap".

### 2.6 The state of the map itself

- `dag/STATE.md` is headed "(2026-11-13)" and carries dated layers that now contradict each other: §4 says of the doors
  "None is a proof" and §10 "No door concluding RH has its hypotheses proved", while §1 and `dag/ROUTES.md` have the root
  closed since 2026-12-13 and list five doors with no hypothesis and no open input. §8 counts 7,110 statements;
  `ROUTES.md` counts 23,800.
- `dag/YM_MAP.md` §§1–6 are "not re-checked against Lean".
- 129 of the 250 automatically composed doors are vacuous (`RH.VacuousDoors`); four more are suspected and not refuted.
- `RH.FamilyNodes.UnitaryTransfer` "as stated … is mis-normalized". `weilFormG` is "a second definition not yet identified"
  with `goldenWeilForm`. `D` has two meanings (`RungDimension`).
- The viewer's twelve areas are all number theory, so the map cannot show the boundary this file is about.

## 3. Where the structure says to push

In the order the gluing table gives, each with what it would make unconditional:

1. **`ρ_Δ`** (`DeligneDelta`) and **`CountCL`**: rank 16's global holonomy, the first matter rung with its glue. Routes in
   the tree: pseudocharacters (`RH.PseudoDelta`), the mass congruence (`deligneDelta_of_single_character'`), the tower
   (`TowerLefschetz`, `pointwise_purity`), Eichler's relation in degree 4.
2. **The 16 Fermat-tree inputs**: Ramanujan at every prime level, and with it every statement that now says "under the
   family's Ramanujan bound": the touch gap, boost and rotation, Hartnoll–Yang at every level, the Čerednik–Drinfeld shtuka.
3. **Mayer's determinant** (`det(1 − L_s²)` is Selberg's zeta): it joins the classical billiard (`GaussMeasure`), the
   quantum one (`BilliardBound`) and the scattering resonances (`ymRenorm_zero_iff_resonance`) in one statement. It needs
   Fredholm determinants.
4. **The wave**: `SymTrivial` at each `k` (`ramanujan_iff_symTrivial`); `k = 2` needs Gelbart–Jacquet.
5. **Kerr from its wave equation** (§2.3): the near-region Casimir from `RH.QueensKerr.kerr`, and the vacuum equations for
   `kerr`.
6. **`α`**: as the review of 2026-10-18 left it: the digit-free muon as the one lead, the tau and the 95.6 GeV scalar as its two tests.
7. **4D**: `SmallBox`, and the class model (`ClassDefect`), the one place a Brandt object could meet the `ℤ⁴` lattice.
8. **The map**: `STATE.md` §4, §8, §10 corrected to the closed roots; a physics axis in the viewer.

Nothing here is filed in `dag/backlog.tsv` or `dag/STATE.md`: no work was started.

## Appendix. What the dag says, section by section (reading notes)

Each line is STATE's content in short; names as STATE gives them.

### STATE §1, the live path, and what hangs off it

- RH root: `RH.riemann_hypothesis` ← `RH.Stitch.riemannHypothesis_of_widen_core` (the widening step at every `n ≥ 2`).
  `n ≥ 3` closed 2026-12-13 by `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis` applied to `RH.OpenAIERH.riemannHypothesis`.
  - The step read three ways, all equivalences in Lean: (a) `RH.WidenRicci.widen_iff_ricci`: the sign of the flowed bracket at
    Ricci time `t = (λ_n² − 1)/2`, `λ_n = log(n+1)/log n`; the steps multiply to `log N/log 3`; the dilated photon leg is the
    Ricci-flowed one plus the mass `(1 − λ⁻²)/4`. (b) `flowedPrimes_input_iff`: the Ricci-scaling door. (c) `widen_iff_moved`:
    `W_n(g)` is `λ_n²` times the zero side with every zero moved to `½ + λ_n(ρ − ½)`; an off-line pair pays `−B²`.
  - `RH.TieOut`: of 467 equivalences 118 tied to RH and 39 consistent; of 607 doors 80 tie.
- GRH root: `RH.generalized_riemann_hypothesis` = `New.grh` (grh-compact). Under it, the record's own reductions, each with
  its open node: Stepanov count on windows; hosts and inert auxiliary integers; lifted rows; the outside tree's `VWin` and
  `HypsAlt`; integer Stepanov systems (`LevelZ`), read in OpenAI's prices (one-site, many-site); distance profiles; the
  Iwasawa tower count; the icosian tower door (`tower_input_iff_rh`; with its maps free it says nothing:
  `RH.HconvLevels.tower_door_says_nothing`; on the Iwasawa tower the convergence is free, and what is open is the
  identification of the limit of the normalised Gram forms with the Weil form, `zero_meets_all_but_reach`).
- OpenAI's ERH in the tree (1077/1077 modules of their Main cone; abc cone 508/508). `RH.BilliardBound.heckeOfDirichlet`
  closes their GRH door with no hypothesis (`generalizedRH_openai`); `ideleEquiv`: their place-indexed idèles are Mathlib's.
  Joins: their Frobenius-class count = Dirichlet character sums = Alpöge's `Gm` at `Level.cyc` (`GmJoin.gm_cyc_eq`); with
  `RH.TwinGoldFqt.windowed_pole`: Lichtman's `F_q[T]` pole argument and the windowed Landau step are one statement in two
  coordinates (`α = q^ρ`, `x = q^s`).
- **The physics on the live path (all named in §1):**
  - Spiral time: `RH.SpiralTime`: an external golden-spiral time field (the Kerr time flow at rate `log φ`) takes every
    window to the proved base; the transport is equivalent to RH (`spiralTransport_iff_rh`, `halfStepTransport_iff_rh`).
  - Two threads: `RH.CrossThread.rh_iff_two_threads`: RH iff every zero's eigenvalue `p^ρ + p^{1−ρ}` is real at 2 and at 3;
    real at both iff the Casimir is real; the photon's deficit is a pure boost `−4ℓ^x sinh²(x log ℓ/2)`.
  - Mode clock: `RH.ModeClock.rh_iff_zeros_clocks`: RH iff every zero's flow `t ↦ e^{(ρ−½)t}` comes back; Wick rotation swaps
    the real modes and the line; the photon is `½ + i/2`.
  - Deep RH: `RH.DRHDoors`; `RH.ClockSum`: one height per character where the clock sum `Σ (z_p + z_p²/2)`,
    `z_p = χ(p)p^{−it}/√p` ("the coin times the clock over the horizon") converges gives `L ≠ 0`; past second order all is
    proved, open is `Σ_p χ(p)p^{−it}/√p`. `RH.KerrFactor.euler_factor_normSq`, `euler_factor_ge`: each Euler factor on the
    line is its prime's Kerr hole and never vanishes. At every level (`RH.GeometricClock.level_deepRH`,
    `RH.DeepEveryLevel.deepRH_every_level`): from the FLT tree's `λ² ≤ 4ℓ` the Satake roots are on the circle and the level's
    clock sum converges off its zeros; the photon's diverges. `ζ`'s clocks `p^{−it}` are not the powers of one Frobenius nor of
    finitely many (`no_single_frobenius`, `RH.PhaseIndependence.no_finite_frobenius`, `log_primes_linearIndependent`): **this
    is where the passage from the levels to `ζ` stops (hconv).**
  - Under GRH (`hecke_touch`, intake, on Alpöge's outside explicit formula): `ψ₀(χ,u) = O(√u log² u)`; front-averaged Euler
    products converge at every non-zero point of the line; `RH.DeepEquiv.deepRH_iff`: deep RH everywhere is the single open
    statement `DeepRHPrimitive`, `ψ₀(x, χ) = o(√x log x)`; `RH.StoppedHole`: deep RH is a uniform stop of the flowed pixel;
    `RH.AlmostDeep`: it holds off a set of finite logarithmic measure; `RH.SquashHeight`: deep RH is the band of heights
    between `log² H = o(log x)` and `√x log x`.
  - **Hawking 1975 on the rungs** (`RH.HawkingRungs`): the redshifted mode is a clock `x^{iγ}` and its continuation gives
    `e^{−πγ}` (`hawking_continuation`); `κ(D) = (D − 2)/(D(D − 1))` with mirror `D − 2 ↦ 2/(D − 2)`, hottest rung `2 + √2`;
    down to `D = 2` emission stops except the superradiant band; Hawking–Page: `1/κ(D) = 3 + 2πT_AdS((D − 2)/2)`, the
    gravitational Hawking–Page point is the photon rung, confined iff `r ≤ R`; the first law holds along the ladder.
  - **Why ½** : past extremal the horizons are `M ± i√(a² − M²)` with real part `M = D/4 = σ` (`kerr_complex_horizons`); a
    zero `½ + iγ` is the rest-rung hole with `a² = ¼ + γ²` (`zero_rest_hole`); `x^ρ + x^{1−ρ} = 0` forces `Re ρ = ½`
    (`mirror_cancel_half`). From GRH (`RH.SpinReal`): every zero of `ζ` and of `L(s, χ)` is the rest rung's hole with real
    spin `ρ(1 − ρ) = ¼ + γ²`; every rung's zeros lie on `Re = ½` or on its spin axis `(D − 1)/2`; every rung's spin axis is
    whole planes plus `spinAxis 2 = ½` and gluing keeps one half; `y^s` is a half-plane mode with eigenvalue `s(1 − s)`, and
    from GRH every zero is one with eigenvalue `¼ + γ²` and amplitude `√y` (`zeta_mode_of_grh`).
  - Lattice states (`RH.LatticeStates`): rungs 8, 16, 24 deconfined and definite, 12 and 20 not; horizons `½` and
    `7/2, 15/2, 23/2`; `κ₊ = 3/28, 7/120, 11/276`; `S = 14π, 60π, 138π`; Hawking–Page temperatures the photon's `T₂`
    eigenvalues 9, 129, 2049 scaled.
  - Green's degrees for `GL_d(𝔽_g)` are the photon's momenta `gⁱ − 1` on the rungs `4, …, 2d`; `D = 2` is the only fixed rung
    of `D ↦ 4 − D`.
  - The Kerr picture of each Euler factor: `RH.Bootstrap.Kerr.euler_term_kerr`, the hole of rung `p + 1` with horizons `p/2`
    and `½`; `RH.KerrDoubling.horizon_pw_double_norm`: `t_{2k} = t_k² − 2` for `t_k = (r₊^k + r₋^k)/a^k`, and at the rung of `p`
    the normalised horizons are the photon's pair `p^{±1/2}`.
  - One dimension per prime: the logs of distinct primes are independent, `ζ`'s line never closes on a torus of two primes.
  - Icosian tower: `rh_iff_tower_pairsWithin`; theta lifts: `ramanujan_iff_theta` at every level family (FLT statements as
    hypotheses); `rh_iff_exponent_in_half_lattice`.

### STATE §2–§3

- Proved with no hypothesis: photon-free positivity at every level `≤ 2`; the whole Weil form at every level `≤ 7/2`; the
  `ℚ(i)` form at levels 3, 4, 5; `WeilCriterionK`, `WeilCriterionE`; the Weil kernel is a positive kernel at every level
  `≤ 7/2` on OpenAI's Yang–Mills modules (`RH.YMPositivity.weilKernel_nnKernel_le_seven_halves`).
- The step at `n` is `PFLevel (n + 1)`; every step is RH. Equivalent in Lean: the rung map at every rung, `Λ ≤ 0`, Li, the
  thesis's RH, every fold rung definite, the curve-tower limit, the Hodge index condition.
- Levels cannot be pushed one by one: `λ(3) = 9.5e−4`, `λ(4) = 9.9e−8`, … `λ(10) = 1.4e−36`.

### STATE §4, the routes (first third)

- **Each prime's term in the certificate kernel is three things at once (all Lean):** `Ex = archKernel − 2 Re` of the log
  derivative of the Grassmann determinant `det(1 − W)`, `W = diag(p^{−s})` (`eulerDet_eq_det`); a sum over loops of every
  length (`Ex_loops`); an inverse Ward factor `1 − poissonK(1/√p, τ log p) = 1/ward 2 p (½ + iτ)` (`euler_term_ward`); and
  **the Kerr black hole of rung `p + 1`**: `1 − poissonK(1/√p, θ) = (r₋ − a cos θ)/(M − a cos θ) = (2 − e)/(p + 1 − e)`,
  `e = 2√p cos θ` (`RH.Bootstrap.Kerr.kerr_poisson`, `euler_term_kerr`, `Ex_eq_kerr`), negative exactly when
  `r₋ < a cos θ` (`Ex_neg_inside_horizon`: `Ex` is negative only inside some prime's inner-horizon window), and at `p = 2`
  changing sign at the bootstrap paper's BTZ threshold `θ = π/4` (`poissonK_two_btz`). The angle `θ` is the prime's clock
  `τ log p`. So the Kerr hole is not an assignment of two numbers: it is the Euler factor's Poisson kernel on the line.
- The fold `α ↦ 2/α` of the two roots of a Hecke factor at 2 is the reflection `D ↦ 4 − D`, which carries rung
  definiteness (`fold_frobenius`); the duality in `√(D − 1)` does not (`duality_preserving_refutes_rh`).
- Number fields as rungs: `ℚ(i)` (the colour square's spectrum is the `D = 2` rung `4ζ·L(χ₋₄)`), `ℚ(√−3)` (the triangles'
  lattice spectrum is `6 L(η₀)`, the photon target), `ℚ(√5)` (the golden field, `E₈` clock's fold identity; `GoldenRH` closed
  2026-12-22 from the two roots).
- Null window route; Connes–van Suijlekom ground states (repaired 2026-11-18: the prefactor must vary with the point).

### STATE §4, the routes (second third)

- Connes–van Suijlekom ground states: a ground state exists at every level (`RH.GroundExists.groundState_exists_of_one_lt`);
  the kernel of `ξ` is a null vector of the whole-line form whatever the zeros are (`kernelNull`, `∫Φ(u)e^{zu}du = ξ(½+z)`);
  open is the overlap `|∫θ_kΦ| ≥ δ` of the ground states with it (measured 0.565 at levels 8–24), or a spectral gap; `hconv`
  is not established by any computation or proof.
- Lee–Yang / Ruelle: `ruelle_core` (multivariate Lee–Yang) proved; prime-built stages never converge to `ξ`
  (`stages_not_tendsto_xi`); open is `XiIsLeeYangLimit` or Vitali's bounds.
- Brandt sites: at every odd prime level the Ramanujan bound of the supersingular `B(2)` from twenty FLT statements; open
  is convergence of the Brandt products to `Ξ`; the product's zeros are the Satake angles `(±θ + 2πk)/σ`, spread by
  Sato–Tate, so the open input is a choice of forms and scales made without the zeros. `Euler23` (across primes) is unused.
- Levinson: the stationary form is translation invariant; `rh_iff_statPos`; positivity on `N + 1` translates of a bump is
  `|refl k| < 1` (a Toeplitz matrix); the Hecke deficit at `q` on a bump is `2q · err · (1 − refl)`.
- Yang–Mills positivity: `RH.YMPositivity.rh_iff_weilKernel`; `RH.YMDictionary.finite_massGap` on any `BrandtTower`; at level
  167 the Hecke step at 2 is a walk on the 15 curves that forgets at `(8/9)ᵗ`; `BrandtTower` instances at the 58 certified
  levels; missing: Brandt matrices at odd primes, Ramanujan at every prime.
- Born–height: the Weil form as a Born square (Gross–Waldspurger) plus a positive height (Gross–Zagier); `heightHalf_iff`;
  the open input is a map from windows to cycles, which is RH.
- Codes: the cube code is the QR code mod 7, mod 23 is Golay; Construction A's sheets; the QR codes at 167, 191, 199 are
  doubly even and self-dual; `riemannHypothesis_iff_golayLock` (theta modularity cited, not ported).
- Jitterbug: the rotation of the unit circle of `ℤ[ω]`; its square state is the `D = 2` rung (`ℚ(i)`), its triangle state is
  `6 L(η₀)` (`ℚ(√−3)`), by the hexagonal count `Hex.r_eq`.
- **Kerr / scattering row (the physics of the approach):**
  - `RH.Paths.Scattering.rh_iff_resonances_quarter`, `isPole_phi_iff` (in the built tree): `ζ`'s zeros are the scattering
    resonances `s = ρ/2` of the modular surface, Satake angle `(γ/2 + i/4) log p`; RH says each resonance's imaginary Satake
    part is `¼ log p`, half the photon's. `ModeMap.omega` is the Lee–Yang variable.
  - `RH.HeckeTouch` (on any `HalfStepFamily`): the photon is at the touch, `q + 1 = 2√q cosh(touch(q + 1))`; under Ramanujan
    every photon-free Hecke value is `2√q cos θ` at a real angle and stays below the touch by `(√q − 1)²`, the Kerr hole's
    distance from extremality; only the photon reaches the touch; `touch(q^k + 1) = k·touch(q + 1)`.
  - `RH.ErgoBand`: the critical strip is the band between the real angles and the touch: `0 < Re s < 1` iff
    `|(Re s − ½) log q| < touch(q + 1)`; the line is the real angles; the pole is at the touch; under Ramanujan no eigenvalue
    of any tower layer is in the band (`tower_ergoregion_empty`). The Iwasawa route's open input `reach` is the map carrying
    `ζ`'s zeros into a tower whose band is empty.
  - `RH.RungsTouch`: the weight-`D/2` Eisenstein photon is `σ_{D/2−1}(p) = 2√(p^{D/2−1}) cosh((D/2 − 1)·touch(p + 1))`, the
    rung's horizon gap; rungs 4, 8, 16, 24, 32 are 1, 3, 7, 11, 15 touches out; at `D = 2` the horizons meet. `RH.E8Touch`:
    `σ₃(p)` is the photon at `q = p³`; `r_{E₈}(2p)` is 240 photons.
  - `RH.CodesLight`: Duursma's zeta of a doubly-even self-dual code has its photon at the touch of `q = 2`; Hamming, `e₈⊕e₈`,
    Golay keep their matter on the real angles; `e₈³` does not. Light moves one half-step per step on every family; the
    speed of light is 1 in every golden frame; `tanh(touch) = p κ₊` is a surface gravity, not a speed.
  - `RH.PhysicsOfRH.SolvedPhysics` (the whole Kerr picture, the step across the touch at every rung, the stretch residuals)
    with `solvedPhysics_iff_rh`; `paper/physics_2026-11-22.md`.
  - `RH.HawkingPage`: every rung in the confined phase of `N = 4` Yang–Mills on `S³` definite ⇔ RH
    (`rh_iff_confined_rungs`); the photon rung is the free Hagedorn point, `z(yRung D) ≤ 1 ↔ D ≤ 4`; the Polyakov loop's
    mass on rung `D` is `√(D − 1)(4 − D)/2`.

### STATE §4, the routes (last third)

- Kerr row, continued. The Kerr flip `r ↦ 2M − r` exchanges the horizons in each prime's term (`kerr_flip_term`); the term's
  pole is the point where the ergospheres touch, which is `s = 1` at every prime at once (`euler_pole_at_touch`,
  `touch_is_photon`); the flip is the shift `b ↦ b + i/2`, not a symmetry of the zero condition, where `s ↦ 1 − s` is.
  Windings: RH iff at every zero some level has `‖(ℓ^ρ)^k + (ℓ^{1−ρ})^k‖ ≤ C(√ℓ)^k` at every winding `k`
  (`rh_iff_winding_bound`); rung and level are one map `kerrRung p D = 1 + p^{D/2}`, `kerrRung (p^k) D = kerrRung p (kD)`;
  `k` windings on rung `D` are one winding on rung `kD`; the kernel's `k`-th loop of a prime is the first loop of rung `2k`
  with Boltzmann weight `e^{−½ k log p}`; **the prime is the ratio `κ₋/κ₊` of the surface gravities of its rung's hole**
  (`prime_is_kappa_ratio`). The bootstrap paper's spectral curve is the Kramers–Wannier relation `sinh τ sinh τ* = 1`.
  Midpoint: `Re ρ = ½` iff `ρ(1 − ρ)` is real and `≥ ¼`. STATE's own caveat: "every statement holds for a pair off the line
  as well, so none puts a zero on it".
- Hodge index, the count: **RH ⟺ no negative plane at any level** (`riemannHypothesis_iff_noNegPlane`), with
  `Aq = weilForm − 2M₀²`; the ghost exists far up the ladder with no hypothesis (`farGhost`).
- The coin: `Λ(½ + it)` is real; RH iff at every height the strip's zeros are no more than the coin's sign changes.
- **Heat per step:** each zero pays `coshPart² − sinhPart²`, its cold and its heat, the heat zero on the line;
  `rh_iff_paysHeat`; `rh_iff_ramanujanBound`, `rh_iff_ramanujanAt` (the window bound `W(T_q v) ≤ 4q W(v)` at one prime is
  RH); zero by zero the Hecke step multiplies the transform at `ρ − ½` by `q^ρ + q^{1−ρ}`, and
  `|q^ρ + q^{1−ρ}|² ≤ 4q ↔ sinh²((β − ½) log q) ≤ sin²(γ log q)`.
- **The Brandt latch, and where it stops:** Brandt pencils `4q⟨·,·⟩ − ⟨T_q·, T_q·⟩` are nonnegative on cusp vectors by
  Ramanujan (FLT, every level). In exponents the pencil summed over a level is the points of the level's curve over
  `𝔽_{q²}` minus Weil's lower bound; at any rung `x` the deficit `4q^x − (a^x + b^x)²` is the rung `2x`
  (`RH.ExponentDeficit`); at every prime level each eigenvalue is `2√ℓ cos θ`, its rung `x` is `2ℓ^{x/2} cos(xθ)`, deficit
  `4ℓ^x sin²(xθ)` (`RH.ExponentEveryLevel`). Converging to `ζ`'s deficit gives RH; **the convergence is RH itself and
  nothing less** (`RH.HconvCore.hconv_iff_ramanujanAt`, `hconv_iff_rh`, `hconv_iff_coin_pays`), "so the levels'
  nonnegativity carries none of it". With the map free the hypotheses are RH (`free_pencil_limit_iff_rh`); the pinned map
  (ℝ-linear, intertwining the Hecke step with `T_q`) reads only at the Satake angles of cusp eigenvalues
  (`pinned_reads_at_satakeAngle`), and the pole's eigenfunction `cosh(·/2)` goes to the photon line.
- Weil–Eichler: Eichler–Shimura on `J₀(N)` from `Fr² − T_ℓ Fr + ℓ = 0` on `Pic⁰` mod `ℓ` (proved in `Vendor/FLT`) through
  `JZeroReduction` (open); `T_ℓ ≡ Fr + Ver` on points from Kronecker's congruence is proved; `ramanujan_every_level` on
  twenty FLT statements.
- Leech and Barnes–Wall locks: `ζ(s)ζ(s − 11) = L(s, Δ) + (691/65520) Z_Λ(s)`; `riemannHypothesis_iff_leechLock`
  unconditional (`DeltaEulerNonvanishing` proved).
- Rung route: an isometry or contraction of a Hilbert space realising `ξ′/ξ` gives the rung map; `D = 4` proved, `D = 2` is RH.
- Sections (Nyman–Beurling): the Grassmann determinant applied to the generator is `ξ` plus tails; Ward convergence proved
  at the top rung (`Re s > 1`) and on the line `Re s = 1`; from Vinogradov–Korobov, no fixed rung below 4.
- One-sided readers: `riemannHypothesis_of_statPos` gives RH with no explicit formula; `rh_iff_secondDiff` (one step, no
  prime); the Weil form's far pairing is a dilation average of `ψ(x) − x`.

### STATE §5, the folders (part 1 of 8)

- `ghost_parity`: the explicit formula as a Krein space; Gupta–Bleuler physical positivity is the zero-side Krein square
  (`physicalPositive_iff_zeroSide`); the photon is the reflection pair `{0, 1}` with the pole moment as gauge condition.
- `ihara_km`, `wilson_cycles`: the Ihara determinant as the Kazakov–Migdal integrand (Gaussian and Haar integrals not built);
  the trace of a power of the edge matrix is the sum of Wilson loops over closed reduced paths.
- `hecke_blocking`: the Hecke operator at an odd prime on the Hurwitz lattice is a blocking step with `ℓ + 1` sublattices.
- `hopf_e8`: the discrete quaternionic Hopf fibration on the 240 roots. `h4_fold`: the `E₈ → H₄` fold is one to one onto the
  icosian ring (`foldEquiv`); the folding clock `C² = C + 1`.
- **`hawking_page` (`N = 4` Yang–Mills on `S³`, 112 theorems):** the rung's Boltzmann variable is `tanh` of half its
  ergosphere touching angle; the photon rung `D = 4` is the free Hagedorn point. The one-loop eigenvalue `2h(j)` continued
  in the spin is the archimedean kernel (`archKernel_eq_oneLoop`: "an identity of definitions, no operator built"); the flip
  kernel is the energy of the prime letters at inverse temperature `½ + iτ`, `ζ` their confined partition function;
  `rh_iff_primeTrace_le_oneLoop`. STATE: **"the two sides are not shown to be traces of one operator."** Each horizon is
  the line where one copy of the primes is at inverse temperature `½`. `S⁷` is two `S³` glued: `rung_join` (`7 = 3 + 3 + 1`);
  the letters of rung 8 are the vectors of `E₈` on `S⁷`, of rung 4 those of `ℤ⁴`/`D₄` on `S³`; `Θ_{E₈} = Θ_{D₄}² + 3Θ_{D₄+v}²`
  (triality proved). STATE: "The paper's field letters and the `D₄` lattice letters are not mapped to each other." The
  Kramers–Wannier duality is a symmetry of the dictionary and not of the zeros (`duality_preserving_refutes_rh`).
- **`thesis_holonomy`:** the horizon equation of the anti-de Sitter black hole is the Hecke factor
  `1 − (2^s + 2^{1−s})t + 2t²` at the place 2; `rungTemp D = 2^{D/4} + 2^{1−D/4}`; the photon rung is at the Hawking–Page
  temperature 3, `D = 2` at the minimum `2√2`; `rh_iff_window_rungs`, `rh_iff_zero_horizons_coincide`. The Brandt series
  `Σ T(n) n^{−s}`: the photon's eigenvalue is `ζ(s)(1 − p^{1−s})ζ(s − 1)`; not built: its continuation, its entries as
  Epstein zetas, the functional equation through the level involution. **Light cone:** in `u = p^{s−½}`, `v = p^{½−s}` a
  shift of `Re s` is a boost and the critical line is the rest frame; the energy is `2√p cosh((σ − ½) log p)`, equal to the
  mass only at `σ = ½`. STATE: "The mass-gap covering rests on boost invariance of the measure, which the zeros of `ζ` do
  not have under shifts of `Re s`; it does not transport as it stands."
- `shell_ladder`: `RH.TouchStep`: `n` enters the prime sum at `log n = 2·touch(n + 1)`; a prime's Ising fugacity is on the
  Lee–Yang circle exactly on the critical line (`fugacity_on_circle_iff`); `σ₃(p) = e^{3τ}·2cosh(3τ)`. `RH.TwelveFold`:
  `Z12 = ζ·L(χ₋₄)·L(χ₋₃)·L(χ₁₂)`, the mode count of the cubic and hexagonal lattices together.
- `eisenstein_congruence`: Mazur's index `numerator((q − 1)/12)` at the 58 certified levels.
- **Latch battery (quick tests):** a form enters only through its angle at `q`, so every nonnegative weighting of forms is
  a positive measure on that angle; least spread 1.28. "Weights on forms carry the smooth part and the terms at the powers
  of `q`, never the other primes' terms."

### STATE §5 (part 2 of 8): function fields, the genus, the Dec 13–14 physics modules

- Von Koch over function fields (`RH.FFCurves`): for every curve over a finite field, no hypothesis: Lefschetz, every
  eigenvalue on the light cone `|α| = √q`, `lcmBound_iff_lightCone`. Over number fields: `ne_zero_of_lcmBoundK`; the converse
  started with two classical nodes `sorry`; `heckeFE_golden`.
- **Glued genus (`RH.GluedGenus`, 518 statements, 516 proved):** the gluing `Z₂ → E8 → Leech` as one genus object (classes,
  `|Aut|`, Kneser neighbours, theta, Siegel mass). Proved: `globalHolonomy_rank8` (`ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³`); Ramanujan's 691 in rank
  16; the descent chain; the shtuka on the quaternion genus (`frob_eq_heckeAt_brandtGenus`, FLT's Čerednik–Drinfeld);
  `ssGenus` (gluing at `p` = Frobenius); `octGenus` (`G₂` over `ℤ`); the `n − 1` ladder centre (photon 32895, rank-16 matter
  1800); the Myers–Perry centre; golden chirality (`frob_golden`). Open: `QuadraticDescent`'s hypotheses; (G); `DeligneDelta`
  (`ρ_Δ`); `CountCL` at odd `p` (quick test gives `τ(3), τ(5), τ(7)` from `E8 ⊕ E8` alone).
- `rank16_holonomy`: `GlobalHolonomy (rank16)` from `CLSpectrum` and `DeligneDelta`; `massGap_rank16_lattice`: gap
  `(1+p+p²+p³)(1 + p¹¹ − τ(p)) ≥ 0` from the lattice, `691 ∣` gap, so `τ(p) ≤ 1 + p¹¹` without Deligne.
- **`shtuka_rungs`:** the fold rungs `D = q + 1` (Kerr hole of mass `D/4`, spin `√(D − 1)/2`, horizons `½`, `(D − 1)/2`) on
  `ssGenus`: the gluing at `p` is Frobenius and the Verschiebung undoes it; at every `ℓ ≠ p` the photon is rung `ℓ + 1`,
  Hecke polynomial `X² − (ℓ + 1)X + ℓ = (X − 2r₋)(X − 2r₊)`, and Ramanujan puts every photon-free eigenvalue's roots on the
  rung's spin circle (`|α| = 2a = √ℓ`, `α = ℓ^s`, `Re s = ½`). `half_on_both_sides`: `r₋ = ½` is `Re s` of the shtuka's cusp
  roots and, under `CriticalLine`, of every strip zero of every `ζ_K`. `ShtukaFamily`: the shtuka at every dimension `8k`,
  `R_{8k} = ⊕_{j<8k−1} εʲ ⊕ ε^{4k−1}`, compression by `ε⁴`, mass gap `≥ 0` at every dimension.
- `rho_delta`: `DeligneDelta` is not reachable through grh-compact (its representations assume `StablyUnram`, so `ρ_Δ` only
  up to a Dirichlet twist mod 5040). `Fabric`: a gluing eigenvalue `λ` on ward `q` is the Kerr hole of mass `λ/4`, spin
  `√q/2`; **its doubled horizons are the Frobenius pair and they meet exactly under Ramanujan** (`horizons_meet_iff`);
  every nontrivial zero is a met hole at every base (`zero_holes_met`). `Fabric G ↔ GlobalHolonomy G` is `Iff.rfl`.
- `phase_independence`: `touch(p + 1) = ½ log p`; the golden Kerr touch is the regulator of `ℚ(√5)`; Hecke angles at distinct
  prime powers are `ℚ`-independent with `π`; `RH.ProofStitch.shtuka_picture_proved` leaves `WardBalanced16`, `CountCL`,
  `DeligneDelta`, `DeligneBound`, `LehmerTau`.
- **`boost_rotation`:** for a step of degree `q + 1` under Ramanujan the vacuum is a boost of rapidity `η = ½ log q`
  (`q + 1 = 2√q cosh η`), matter a rotation (`λ = 2√q cos θ`), decay per step `cos θ/cosh η ≤ sech η`, gap
  `2√q(cosh η − cos θ) ≥ (√q − 1)²`. Hecke at `p^k` on matter is `√q^k` times the spin-`k/2` character of `SU(2)`; eight
  dimensions up is a boost of rapidity `4 log p`; velocities compose relativistically.
- `exchange_coupling`: the coupling as the Kneser neighbour exchange; rank 16 at `p = 2`: `0.2293`; limit `π_Eπ_D =
  115830/691²`. Against `sin²θ_W`: "range contains its running, no prime matches" (receipt).
- **`class_gauge_bridge`:** a Ramanujan step at `q` against the one-link `SU(2)` class law `e^{2β cos θ} sin²θ` (defined by
  its integrals): Hecke is Clebsch–Gordan; strong coupling is Haar = Sato–Tate; exactly one `β*(q)` has
  `r₁(β*) = sech(½ log q)`. STATE: "Not the deconfinement crossover"; "Open, untouched: whether a class model exists for
  the 4D gauge theory at weak coupling".
- **`horizon_hecke`:** in `AdS_{d+1}` with `r₊ = ρR`, `4πRT = dρ + (d − 2)/ρ`, `q = d/(d − 2)`, `λ = 4πRT/(d − 2)`: the
  horizon equation is `1 − λρ + qρ² = 0` (`horizon_is_hecke_factor`); `ρ = q^{s−1}` gives `λ = q^s + q^{1−s}`, and the
  small/large exchange is `s ↦ 1 − s`; the minimum temperature is the Ramanujan bound `2√q`; the Hawking–Page point `ρ = 1`
  is the photon `q + 1`; the degree is whole only in `AdS₅` (`q = 2`) and `AdS₄` (`q = 3`).
- `kerr_cft`: on the hole of `λ`, `2πT_L = λ/(2√q)`, `2πT_R = √(λ² − 4q)/(2√q)`; at the photon `(cosh η, sinh η)`; at the
  Ramanujan edge the extremal value; `√q·2π(T_L ± T_R)` is the Frobenius pair. `double_copy`: `λ² − 2q = T_{q²} − q`,
  gravity at `p` is electromagnetism at `p²`. `frobenius_couplings`: multi-prime gap on the critical surface.
- **`hecke_lee_yang`:** a gluing with reciprocity has symmetric nonnegative exchange fluxes, so its Ising model has every
  zero on `|z| = 1`, at every `β`, prime and genus (from `ruelle_core`).
- `hecke_angle_law`: Kesten–McKay is `(1 − r²)·Haar/det_adj(1 − rV)`, `r = 1/q` (SU(2) with one adjoint letter); negative,
  now a theorem: no Wilson coupling reproduces it past spin ½ (`plancherel_ne_wilson`, `wilson_lt_edge_couplingStar`).
- `hecke_gauge`: the Hecke law is the Kazakov–Migdal integrand on the one-loop and two-site cycles; the Hecke weight as a
  plaquette action is centre-blind (an `SO(3)` weight).
- `primon_average`: Hartnoll–Yang's primon formula as the Plancherel average of the horizon factor, and where it stops (the
  Hawking–Page radius is outside the Ramanujan radius).
- `fabric_entropy`: Cardy = area/4; `S₊S₋ = (2πJ)²` is `αβ = q`; the one-prime charged primon gas sums to
  `1/(1 − λρ + qρ²)`. STATE: "only ratios are physical; no arithmetic entropy (reader's test, negative)".
- `horizon_free_energy`: `dF/dρ = ρ^{d−3}(1 − λρ + qρ²)`; the Wilson fermion massless exactly at Hawking–Page; the 5D
  two-spin Myers–Perry horizon is a Hecke-type quadratic whose Ramanujan bound is extremality.
- **`gap_survival`:** every cusp mode of `B₂(167)`, `B₃(167)` survives the gap floor `1 − sech η`; the α Banach map: at 167
  `137 + Tr[B(β − B)⁻¹]` has exactly one fixed point in `[135, 138]`, in `[137.0315, 137.0322]` (`alpha_fixed_point_167`).
- `rank24_ladder`: `gap₁₆(p) = (1+p+p²+p³)(691/65520) r_Λ(p)`, `gap₂₄ = σ₁₁(p²) − τ(p²)`; every prime of the rank-24 Siegel
  mass numerator divides a gap.
- `tensor_physics`: OpenAI's ERH machinery read in the record's terms: Bose density, tags as chemical potentials, Dwork's
  `π^{p−1} = −p` with `p − 1 = 2(r₊ − r₋)` at rung `p + 1`.
- `proof_stitch`: the Kerr picture holds from either proof (`kerrPicture_alpoge`, `kerrPicture_openai`); a Gauss sum mod `p`
  is the Satake point on the spin circle of rung `p + 1`. Open: the matter seam (`sphericalCompat_std` to
  `UnitaryHolonomy5040`, not a definitions match).

### STATE §5 (part 3 of 8): Dec 14 modules

- `e8_anisotropy`: E8's shells break round symmetry first at degree 8 with defect `−(3/2)τ(n)` for every `n`; at rank 16 at
  degree 4.
- `shell_door`: the twist mod 5040 is pinned by inertia at 2, 3, 5, 7 (given `ShellInertia`).
- **`ogg_shtuka` and `deuring_bridge` (144 theorems):** on the supersingular genus the shtuka's operator at its own prime is
  the identity exactly when Frobenius fixes every supersingular place; Frobenius is an involution of the places under the
  Čerednik–Drinfeld data. Nodes `Ogg`, `OggCurves` (flip trivial iff `p` is a Monster prime; measured at the 15 primes).
  Deuring both ways from the Fermat tree's statements; Deuring's Frobenius criterion and endomorphism theorem at every prime
  (Pizer's algebra). **Frobenius as a quarter turn and the Schwarzschild epoch:** on `y² = x³ − x` at `p ≡ 3 mod 4`,
  `ι² = −1`, `π² = −p`, `πι = −ιπ`, the relations of `(−1, −p)`; the flux corner `y² = x³ + 1` gives `(−3, −p)`. The CM
  epochs `j = 8000, 54000, 287496, 16581375` supersingular at their inert primes. Open: the split direction,
  Eichler–Shimura and Jacquet–Langlands at level `N`.
- `tree_trapping`: a point defect on the `(q + 1)`-regular tree traps a bound state exactly above `2 sinh η`.
- `vertex_walks`: `Tᵏ = Σ_j m(k, j) q^{(k−j)/2} T_{p^j}` with spin-½ ballot multiplicities; the photon's share is the
  Eichler weight.
- **`alpha_digits` (72 theorems, written fresh):** invariants read off `B₂(167)` (`σ_k = Tr Bᵏ`, `H = 15`, `n_c = 3`,
  `N_B6 = 144`, `b = 7`; `S = 5`, `Z_A = 12` and the base 240 "taken as the thesis's framework definitions"); backbone
  `137 = N_B6 − b = σ₁σ₃ + 1`; the digits `c = (1, −2, 16, −8, −97, 113, 35, −26)` the unique integer solution of `A·c = rhs`;
  `δ = 22747610304954587/5503765708800000000`; the map `β ↦ 137 + Tr[B(β − B)⁻¹] + δ` has exactly one fixed point for
  `β > 3`, in a kernel-checked window of width `10⁻²¹` at `137.035999083999997850…` (`alpha_fixed_point`,
  `alpha_theorem`). STATE: CODATA 2018 to within `10⁻⁷` of its uncertainty, `4.4σ` below CODATA 2022. (To check in Lean:
  what `rhs` is.)
- `zeta_ladder`: `ζ(1 − k)` is `1/(integer)` exactly when there is no level-1 cusp form of weight `k`
  (`k ∈ {2, 4, 6, 8, 10, 14}`); `240 = 2/ζ(−3)`.
- `moonshine_levels` (receipt, mixed): the shtuka's flip at composite level against the Monster's classes at 64 levels.
- `cm_corners`: `i` and `ρ` are the elliptic points and `FabricEntropy`'s attractors; Eichler's trace formula at 167;
  **Turok's real family on Hartnoll–Yang's billiard** (Legendre's `j`).
- `mixed_eichler_shimura`: `Fr² − T_ℓ Fr + ℓ = 0` on `Pic⁰` carried to `J₀(N)` through `JZeroReduction` (open);
  `PlaceCongruence 1` proved at every place; open `PlaceCongruence N`, the reduction, Frobenius to `Fr`, injectivity on
  torsion. grh-compact's unitary congruence relation is not wired (the matter seam).
- `code_ladder`, `code_descent` (135 + 172 theorems): Construction A of `k` Hamming blocks gives `E₈ᵏ`; Golay gives a
  rank-24 even unimodular lattice with roots `A₁²⁴`; Duursma code RH for Hamming, Hamming², Golay, not Hamming³;
  **`shtuka_from_one_hole`**: the code tensor is `hole^{⊗m}` (Plotkin), units 2, 4, 24, 240 for `m = 0..3`, determinant 1
  iff `m = 3`; the middle Reed–Muller codes give even unimodular lattices at ranks 8, 32, 128.
- `shtuka_mass_law`: for any reciprocal integer gluing the mass numerator divides the cusp determinant, at every rung `8k`
  and every prime; rank 16: 691; rank 24: `131·283·593·617·691²·3617·43867`.
- `lucas_diophantine`: `heckePow q λ k = U_{k+1}(λ, q)`; the norm invariant `V_k² − (P² − 4Q)U_k² = 4Qᵏ` is `cosh² − sinh² = 1`
  for the boost and `cos² + sin² = 1` for matter.
- **abc:** OpenAI's abc builds on our pin (508/508); Fermat–Catalan, asymptotic Fermat; abc over `ℕ` and Mason–Stothers over
  `k[X]` are one statement; at `ℚ` OpenAI's abc is Alpöge's height inequality, both ways (`abc_iff_height_rat`); effective
  abc from Alpöge's effective subspace theorem (exponent `B`, not `1 + ε`).
- **`frey_stitch` (142 theorems):** Szpiro for Frey curves is OpenAI's abc, both ways; Hasse invariant = Deuring's
  polynomial; `#W(𝔽_q) = 1 − hasse` in `𝔽_q`; Alpöge's conductor of the Frey curve is `rad(abc)`; `S₂(Γ₀(2)) = 0` proved;
  the Tate module built; `spin_circle`: `|α| = √q`, `#W(𝔽_{qᵐ}) = qᵐ + 1 − 2√qᵐ cos mθ`. Missing: `T_ℓ ≅ ℤ_ℓ²`, continuity,
  modularity, level lowering, Ribet's supersingular module.
- `mass_congruence`: modulo each mass prime the shtuka's matter is the photon; that rigidity kills the 5040 twist
  (`twist_rigid`); open: a Galois representation woven to the genus's own trace at every prime.
- `erh_bridge`: Formal Conjectures' ERH for every number field from OpenAI's `dedekindZeta_criticalLine`; Green 93.
- `absolute_shtuka`: a CANDIDATE (STATE's word) assembled from the tree: a lattice modification with legs at primes,
  degree change `Σ v_p log p`; `e8Shtuka` a full instance with `globalHolonomy_rank8` as its Frobenius equation.

### STATE §5 (part 4 of 8)

- **`cd_balance` (179 theorems): Čerednik–Drinfeld at the lattice level with ∞ as a leg.** Right multiplication by `π` has
  determinant `nrd(π)²`; as a modification the shift is never balanced at the finite legs; with ∞ as a leg it is balanced
  exactly at scale `1/q`, lengths `q^{−1/2}`, where `x ↦ xπ` is an isometry. STATE: **"The `1/2` is the spin circle's `√q`."**
  A global `γ` exists at the class-number-one primes 2, 3, 5, 7, 13; `finite_classSet` for every order of a definite
  algebra; `cd_ss_shtuka`: the real lattices of `R`, `γR` with the supersingular genus as moduli are a shtuka with leg `q'`,
  Ramanujan at every `ℓ ≠ q'` (FLT statements as hypotheses). The `q' = 2` modification lifts to the octavians at the same
  scale `1/2`; not proved: any octonionic Frobenius; the Frobenius equation in Drinfeld–Lafforgue form.
- `absolute_shtuka` test result: at a fixed metric it fails at C (Čerednik–Drinfeld) and D (Frey, never balanced); C passes
  with ∞ as a leg.
- `alpoge_verified`: Alpöge's 41 statements verified outside the tree (Sutherland's report); not closed by any of them:
  `GlobalHolonomy` for the matter, the Frey curve's ℓ-adic representation, modularity, Mazur–Ribet.
- `shtuka_three`: rank 24 on the 24 Niemeier classes: simple spectrum at `p = 2`, mass gap `≥ 4197825 = 3⁵·5²·691`,
  connected; closed from named nodes by `RH.GaloisBlocks.globalHolonomy_rank24`.
- `prime_ladder`: for every `p ≡ 7 mod 8` the extended QR code gives an even unimodular lattice of rank `p + 1`;
  `three_ladders` (blocks at `8k`, holes at `2^{2r+1}`, primes at `p + 1`) meet at 8, 24, 32. `delta_step`: the extremal
  code's image is never the extremal lattice (48m roots). `turyn`: Golay is three copies of OpenAI's rung-3 tensor glued
  with an APN twist (field inversion on `𝔽₈`); the same glue on three `E8` is even unimodular rootless of rank 24.
  `twist_ladder`: the twist's Walsh transform is the Kloosterman sum, a Frobenius trace. `leech_lattice`: ported, tied to
  the tree's Golay code; 196560 minimal vectors.
- `jitterbug`: the twist family `P(t)`; a 5-design exactly at `t = φ^{±1}`; Wick: the twist is the boost at `q = t⁻²`.
- `frey_collapse`: at odd `p ∣ ABC` a node, `#E_ns = |K| − χ(c)`; the split pair `(1, p)` is the vacuum / Kerr pair.
- `beal_port`: OpenAI's Beal (926/926), `beal_bridge`: no Frey package with no hypothesis.
- **`gaussian_shtuka`:** `ℤ² = ℤ[i]` is an absolute shtuka with one leg and no hypothesis at every `p ≡ 1 mod 4`, the second
  hypothesis-free family after `E8`; count `1 + χ₄(p)`; no shtuka at inert primes.
- **`wilson_hecke`, `wilson_bessel` (Seth Schultz's chain):** `0 < W_k < H_k < W_1^k`: the Hecke edge `H_k = (k+1)/B_k(η)`
  between the Wilson ratios `W_k = J_{k+1}(2β)/J_1(2β)` at every coupling matched at spin ½
  (`RH.WilsonEdgeODE.wilson_sandwich`).
- **`shtuka_rh`:** each hypothesis-free rung's Frobenius determinant is its Euler polynomial, and RH in the tree puts the
  zeros on shifted lines: `ℤ²` gives `ζ_{ℚ(i)}`; `D4` gives `ζ(s)ζ(s−1)²ζ(s−2)`; `E8` and the photon at every rank are
  products of shifted `ζ` with zeros on `Re s = j + ½`. Not claimed: rank 16 beyond the photon (`L(Δ, s)` and its RH are
  not in the tree).
- `dedekind_line`: `ζ_K ≠ 0` on `Re s ≥ 1` for every number field; Alpöge's ERH statement is a theorem (`alpoge_erh`).
- `gaussian_ladder`: `PFLevelK x` says the Gaussian shtuka's prime side is at most the archimedean side on pole-free
  windows; `Λ_K(p^k) = log p · tr ρ(σᵏ)`; the ladder at 2 is ranks 2, 4, 8 with `down = 2, 2², 2⁴` and scale `1/2`.
- **`turok_cm_hartnoll_mp` (981 theorems):** the hole `M = λ/4`, `a = √q/2` has two real horizons, one double, or none
  exactly as `λ² >, =, < 4q`; a tempered `2√q cos θ` is over-extremal with horizons `√q e^{±iθ}/2` on `‖r‖ = a`; the photon
  is sub-extremal with horizons `q/2`, `1/2`. Myers–Perry: one spin has a horizon iff `4a² ≤ μ²` (`D = 4`), exactly one for
  every spin in `D ≥ 6`; five-dimensional two spins has none exactly in the tempered window. STATE: **"Identified only:
  tempered = over-extremal as physics; Turok's time modulus = Hartnoll–Yang's space modulus."** Turok's corners from
  Legendre's `λ`; Hartnoll–Yang's `β` variables, walls, isotropic point. `RH.SheetSwap` (Boyle–Turok read in full): `m ↔ 1/m`
  is the Frobenius pair of `X² − (x − 2)X + 1`, his Friedmann turning points are twice the horizons of a hole;
  close-to-flat, Einstein static, far-from-flat are over-extremal, extremal, sub-extremal. `RH.SupersingularJ`: the fifteen
  supersingular `j` in `𝔽₁₆₇²`; `brandt167` is `T₂` on the supersingular locus (a theorem, no longer data); `frob167` is the
  Frobenius. `RH.ModularHole`: for `g ∈ SL₂` of trace `t`, `det(μ − g)` is 4 times the horizon function of `M = t/4`, `a = ½`;
  elliptic, parabolic, hyperbolic are over-extremal, extremal, sub-extremal. `RH.RungHoles`: rungs of dimension 1, 2, 4, 8
  spin in 0, 0, 1, 3 planes. `RH.GlobalHoles`: the rank-8 global holonomy is a family of holes at `q = p⁶`, photon centre
  extremal at exponent `3 = rotationPlanes 8`. `RH.LadderHoles`: the photon holonomy at every rank is unconditional
  (`hasGaloisRep_photon`); ranks 16, 24, 32 centres at `rotationPlanes n` = 7, 11, 15; rank 16's `τ`-holes over-extremal
  iff `τ(p)² ≤ 4p¹¹`. `RH.Rank24Holes`, `Rank24Params`: the 24 Niemeier eigen-systems as Chenevier–Lannes' parameters.

### STATE §5 (part 5 of 8): the rest of `turok_cm_hartnoll_mp`, Wilson loops, Mordell–Weil, BSD

- **`RH.SpinHalf`:** a weight and a dimension share `spinAxis k = k/2 − ½`, the planes plus `spinAxis 2 = ½`; every
  over-extremal hole of weight `k` has its local zeros on `Re s = spinAxis k`. **The half and time:** the sheet swap
  `α ↦ q/α` (Turok's `m ↔ 1/m`, the Frobenius pair) is `s ↦ (k − 1) − s`, and it equals time reversal `s ↦ s̄` iff
  `Re s = spinAxis k` (`reflect_eq_conj_iff`). STATE: "Identified, not proved: the sign of `Im s` as the arrow of time."
- **`RH.SelbergHalf` (Hartnoll–Yang, De Clerck–Hartnoll–Yang read):** the Laplacian eigenvalue `s(D − 1 − s)` on `ℍ^D`
  (their Wheeler–DeWitt equation, `D = 2, 3`) is the hole of mass `spinAxis D`; Selberg's bound `λ > spinAxis(D)²` is
  over-extremality, an exceptional eigenvalue a sub-extremal hole; a symmetric operator above `spinAxis(D)²` puts every
  eigenvalue's `s` on the axis with swap = time reversal (`hilbertPolya_half`); their local `Γ_p` is a pure phase on
  `Re s = ½`; `rh_iff_selberg_zeros`: RH is Selberg's bound at the zeros of `ζ`.
- **`RH.Glue`, `RH.GlueAll`, `RH.HalfLineFE`:** no `GL₁` character glues a cusp form (`gl1_glue`); a common eigenvector of a
  glued genus fixes its eigenvalue at every prime: one vector, every place; the glued `Γ` over any finite set of places and
  ∞ is a pure phase on `Re s = ½` (`adelic_phase`); Hartnoll–Yang's `∏_ν Γ_ν` is not absolutely convergent, any limit of the
  partial products on the line is a phase; `Λ̃(1 − s) = i^k Λ̃(s)` for every level-one cusp form, `Δ`'s is real on
  `Re s = ½`: the global sheet swap is time reversal (`delta_real_on_line`). STATE: "Hartnoll–Yang's own waveforms are
  level-1 Maaß forms, on no definite genus: their global object is the waveform (`GL₂`), not a character."
- `RH.GaloisBlocks`, `ArthurSeries`, `RungSeries`: the Frobenius equation by blocks; one node `ArthurBlocks ℓ G` gives
  `GlobalHolonomy` at every rank; rank 2 and 4 with no hypothesis, the photon at every rank, ranks 8, 16, 24 through nodes.
- `RH.BerryPhase`: every Satake angle is a spin-½ Berry phase around a cone; a tempered Hecke eigenvalue is `√q` times its
  holonomy's trace; the Hecke tower is `sin((n+1)θ)/sin θ` (Hartnoll–Yang eq. 13).
- `RH.CayleyDickson`, `RootlessRungs`, `RootlessCount`, `HoleToLine`: quaternions associative, octavians alternative, the
  rank-16 double has zero divisors (8 is the last composition rung); past 16 the change is in the lattice: rootless even
  unimodular rank-32 lattices from `RM(2,5)` and `QR(31)`, each with exactly 146880 norm-4 vectors; `hole_to_line_32`.
- `RH.RamanujanBlock`, `EtaExpansion`, `PseudoDelta`, `UnitaryBridge`: `ρ̄_Δ` mod 691 built; `TauLink` proved; a route to
  `ρ_Δ` by pseudocharacters (open: the rest of the 691-adic sequence); grh-compact's attached representation in the
  record's terms in rank two.
- `RH.LefschetzTau`, `TowerCancellation`, `RankinPower`, `WeilOne`, `TraceCoeff`, `DworkCoeff`: `τ(p)` as a point count on
  the `j`-line (kernel-checked at six primes); `DeligneBound` is square-root cancellation along the tower `𝔽_{pⁿ}` given
  `TowerLefschetz`; the analytic core of Deligne's Main Lemma (`pointwise_purity`); the `Sym^m` point sums are exponential
  sums (Dwork). Still nodes: the trace formula with coefficients' weights, `H²_c`, Lefschetz pencils, Kuga–Sato.
- `RH.E8Modular`, `E8Harmonic`, `E8Jitterbug`, `HeckeTau`, `DeltaEuler`: `θ_{E8} = E₄` a second way; `Δ` as a harmonic theta
  series of `E8`; the Hecke operator `T_p` on level-one forms built (Mathlib has none), `τ(p²) = τ(p)² − p¹¹`; the Euler
  product of `L(Δ)`. The term-by-term bound from E8's one class is weaker than Ramanujan (receipt negative): a better bound
  needs cancellation between neighbours.
- `RH.CodeZeta`: Duursma's zeta of Hamming and Golay: RH for both codes; Golay is five over-extremal holes at `q = 2`.
- `RH.ModularHoleZ`: every `g ∈ SL₂(ℤ)` is the hole `M = tr/4`, `a = ½`.
- **`RH.HartnollTurok`, `FriedmannBilliard`, `TurokRecent`:** the ratio of Hartnoll–Yang's two conformal weights is Turok's
  modulus, `m = s/(1 − s)`; Turok's `x` is the reciprocal Wheeler–DeWitt eigenvalue; the sheet swap `s ↦ 1 − s` is `m ↦ 1/m`;
  the critical line goes to the close-to-flat circle; Turok's universe `(λ, κ, r)` is a point of Hartnoll–Yang's half
  plane with exponents `β₁ : β₂ : β₃ = 3κ : 2λ − 3κ : 2r − 3κ`, walls `κ = 0`, `3κ = λ`, `λ = r` (`friedmann_billiard`); odd is
  Dirichlet (`dirichlet_iff_odd`); the free boundary condition fails for every Kasner solution, Hartnoll–Yang's regime
  (`kasner_not_free`); their exponents lie on a hyperboloid whose quadratic is minus Turok's discriminant. STATE:
  "Identification: that the two half planes are one."
- **`RH.GeneralSeat` (no hypothesis):** `Seat s` (sheet swap = time reversal, Wheeler–DeWitt eigenvalue `¼ + (Im s)²`,
  Turok's modulus on the unit circle, the Hecke pair within the Ramanujan circle at every base) iff `Re s = ½`
  (`seat_iff`); every strip zero is seated for every Dedekind zeta, every finite-order Hecke character, every Artin
  representation, every Dirichlet character, `ζ`, and the photon of every rank. Hartnoll–Yang's global adelic character
  for `GL₁` is OpenAI's idèle-class `HeckeCharacter`. On every half-step family the one negative square of
  `4q⟨u,u⟩ − ⟨Tu,Tu⟩` is the photon (`ghost_is_photon`).
- **`RH.GeneralGLn`:** for `GL_n` the object that glues the places is a continuous ℓ-adic representation of `Gal(ℚ̄/ℚ)`;
  two with the same Frobenius traces, one irreducible, are conjugate (`glue_unique`). Open: existence of the
  representation over `ℚ`; temperedness and zeros on the line for infinite image.
- **`seth_wilson_notes`:** Wilson loops of class laws: the SU(2) character product formula makes the spin-`k/2` ratio
  multiplicative, hence the area law; at `β*(q)` the fundamental tension is `log((q+1)/(2√q))`; `RH.MigdalJoin.migdal_torus`:
  the lattice torus with product Haar measure on SU(2) has `Z/Z_β^A = Σ_j W_j(β/2)^A` (Migdal's expansion proved); every
  Ramanujan cusp mode is suppressed against the vacuum by at least `H_k`. Not joined: `IharaKM` over the Brandt multigraph
  itself; Seth's other seven notes are 4D Track A ("the large-beta tail open by his own statement").
- `mordell_weil`: Mordell–Weil for every elliptic curve over a number field (Stoll, ported), the canonical height.
  `bsd_rank`: under `WeakBSD` the order of every continuation is the rank; OpenAI's local model on the shtuka objects
  (`FrobeniusGraphs`: graph positivity iff `t² ≤ 4`); all primes as one modification balanced at scale `1/N`.
- `lisi_triality`: Lisi's `e₈` triality is an order-3 element of `W(E8)` outside `W(D8)`; the degree-8 defect on every shell.
- `eichler_relation`: toward `CountCL`: the relation needed is the Siegel one in degree 4; (I) the Ikeda lift is the deep
  input.

### STATE §5 (part 6 of 8): Dec 21–23

- **`billiard_bound` (393 theorems), Hartnoll–Yang's table `0 ≤ x ≤ ½`, `x² + y² ≥ 1`** (the Wheeler–DeWitt wave near a
  singularity, arXiv:2502.02661 eq. 4–6): `energy_bound` (`4π²∫|ψ|²/y² ≤ ∫|ψ_x|²` for every `C¹` function vanishing on the
  walls); Green's identity with no decay assumed at the cusp; every nonzero finite-energy wave has `Re s = ½` and
  `(Im s)² ≥ 4π² − ¼` (`wave_on_half_line`): Selberg's bound for the odd level-one waves. **A wave exists** (`exists_wave`:
  an odd level-one Maass form, built as an eigenvector on an eigenspace of a compact symmetric smoothing operator on `L²` of
  the table). **A Hecke wave exists** (`exists_hecke_wave`), `T_p` is symmetric on `L²` of the table (`heckeOp_symm`), so
  every `λ_p` is real; infinitely many pairwise orthogonal waves (`exists_heckeWave_seq`). Attack point:
  `|λ_p| ≤ 2√p`, Ramanujan–Petersson for Maass forms. Not covered: even waves, `ℍ³`, other levels.
- **`frontier_de_sitter` (443 theorems; De Luca–Silverstein–Torroba, all 289 equations accounted for):** the volume
  potential `xⁿ(A − Bx + Cx²)` is the Hecke quadratic at `λ = B`, `q = AC`; at a well the vacuum energy is positive, zero or
  negative exactly when the hole has no real horizon, is extremal, or has two (`vacuum_regime`); a positive well exists
  exactly when `sin θ < 1/(n + 1)`. The wall's fractional flux is `E8`'s glue (`−1/3`). The paper's reference potential has
  a positive local minimum in all eleven fields (`exists_deSitter_minimum`). The energy is the dark energy `λ` of
  `RH.FriedmannBilliard`; the sign of the vacuum energy is Selberg's trichotomy (`vacuum_selberg`). The lattice of walls
  is `E₈ ⊕ U`; the eight kept fluxes are the Hurwitz units `½(1 ± i ± j ± k)`. **The sheet swap is Frobenius at every
  ramified prime** (`star_frobenius`: `ρ(x̄) = ρ(x)^p`), on a maximal order at every prime (`frobenius_every_prime`).
  STATE: "the Hecke join is an identity of quadratics"; "Not claimed: that the full theory has the vacuum … or any map from
  the compactification to a curve".
- `quaternion_rung`: the Hecke operator of the quaternionic billiard on `ℍ⁵` for the Hurwitz order at every `n`
  (`hurwitz_hecke`). Open: commutation, symmetry, the Laplacian and waves on `ℍ⁵`, the icosian instance.
- **`yang_mills_theta` (169 theorems):** from the lattice integral over product Haar measure (`torusZ`, through
  `migdal_torus`): continuum limit `Σ_k e^{−k(k+2)t}`; Mellin transform `Γ(s)ζ(2s)`; area duality `t ↔ π²/t`;
  `riemannHypothesis_iff_ymTorus`; the Hecke side: the torus matched to `p^{1/(N+1)}` converges to the torus of area
  `(log p)²/24`; SU(3): the Casimir is the Eisenstein norm, transform `Γ(s)3^s(ζL(χ₋₃) − ζ(2s))` with no hypothesis; genus
  `g`: `Γ(s)ζ(2s + 2g − 2)`. STATE: "Two dimensions only; the SU(3) lattice limit is not done." In `hartnoll_adelic`: the
  torus's transform vanishes in the strip exactly at the modular surface's scattering resonances
  (`ymRenorm_zero_iff_resonance`).
- `hole_placement`: the radii between the two horizons of rung `q + 1` are OpenAI's fundamental band for `q`; a hole glued
  by its Frobenius root is a torus of shape `θ/(2π) + i log q/(4π)`, the Satake angle the twist; two primes span no common
  torus.
- **`hartnoll_adelic` (714 theorems; Hartnoll–Yang 2612.30019, Hartnoll–Zhiboedov 2611.41791 read equation by equation):**
  - their walls are `AE₃`'s simple roots; the waves vanish on their M-theory billiard's walls; their Kasner exponents are
    the roots of `X³ − X² + 256/j(−u)` with Legendre's `j` (`kasner_cubic`), the Schwarzschild epoch at `j = 1728`.
  - **The wave's `L`-function:** Whittaker expansion `a_n(y) = C_n √y K_ν(2π|n|y)` (ODE uniqueness, finite energy); Hecke's
    recursion on the `C_n`; Euler product; completed `Λ` entire with `Λ(w) = −Λ(2 − w)`; **no `GL₁` glue of the wave's local
    characters exists** (`wave_no_global_character`, `no_twisted_eisenstein`, `no_hecke_character`: Hartnoll–Yang's
    eq. 117 answered at every level and in adelic form); Rankin–Selberg's theorem for the wave (`rankin_continuation`);
    `R(s) = (|C₁|²/2) ξ(s) Λ(Sym², s)`; Ramanujan–Petersson on average; `|λ_p| ≤ p + 1` with no hypothesis (exponent `½`
    against Ramanujan's `0`); `λ_p² ≤ 4p` iff every symmetric power obeys the trivial bound (`ramanujan_iff_symTrivial`);
    the symmetric square's trivial bound gives exponent `¼`. Unterberger's Maass proof is withdrawn; on our wave his
    Theorem 8.4 is exactly `λ_p² ≤ 4p`.
  - the continuation of `E(z, s)` by Riemann's theta method, `E*(z, 1 − s) = E*(z, s)`.
  - **The half is the zero-temperature rung** (`half_cold_rung_iff`): `κ(D) = 0`, `r₊ = r₋` and `spinAxis D = ½` each hold
    exactly at `D = 2`; at every rung the Frobenius swap is time reversal exactly on `Re s = r₊`. Not joined: the 8D cell's
    Kerr/CFT, the second law to a rung temperature, holography.
  - **BKL:** the epoch map `bkl` (`u − 1` for `u ≥ 2`, `1/(u − 1)` for `1 < u < 2`) is Hartnoll–Zhiboedov's bounce up to a
    permutation of the exponents (`bkl_kasner`); the CM epochs are periodic universes (`epoch8_periodic` …; "that these `j`
    are CM is cited, not proved"); Mayer's operator `L_s`, `(L_s 1)(0) = ζ(2s)`, the Gauss density a fixed point of `L₁`,
    the Gauss measure invariant (`gaussMap_measurePreserving`), the eras move by the Gauss map (`bkl_era_gauss`). "Mayer's
    theorem (`det(1 − L_s²)` is the Selberg zeta) is not in the tree: Fredholm determinants are not in Mathlib."
  - the Schwarzschild epoch `y² = x³ − x` is supersingular exactly at `ℓ ≡ 3 mod 4`, the flux corner `y² = x³ + 1` exactly at
    `ℓ ≡ 2 mod 3`; after Deuring the record's two algebra families `(−1, −p)`, `(−3, −p)` are the endomorphism algebras of
    BKL's two special epochs. The touch, dilation and ergosphere on the bounce map (`cycle_trace_touch`, `bounce_strip`,
    `epoch_in_ergoregion`). Lévy's mean dilation of the eras is `ζ(2)/log 2`. Hartnoll–Yang's `ℓ = 0` sector at every
    level: no phase transition (`hy_level_photon`).
- **`transfer_operator`, `one_box`:** the 4D `SU(N)` transfer operator is compact, symmetric, positive; the partition
  function is `Σ λ_i^L`; `UniformGap N β` for `0 ≤ β ≤ 1/160`; from one box at larger `β`. Open: `SmallBox 2 β` at weak
  coupling, that is `Φ < 1/320` (electric flux confinement on one box) and `u₀ < 1/160`; the bridge to OpenAI's law.
  STATE: "Nothing imports `RH.OneBox`".
- **`rotor_lee_yang` (388 theorems):** `leeYangRotors`, no hypothesis: for `O(D)` spins, `D ≥ 2`, ferromagnetic couplings,
  every zero of the partition function in the field is purely imaginary (heat flow on the sphere, Grace's theorem);
  `rotorDecay`: truncated correlations decay exponentially, uniformly in the volume, in a nonzero field. `D = 4` is the
  gauge group (`S³`'s measure is `sunHaar 2`): `su2_leeYang`; with one direction of links free the 4D Wilson action is
  such a ferromagnet (`wilson_dir_leeYang`, `wilson_dir_decay`).

### STATE §5 (parts 7–8 of 8): Dec 23 and the earlier Dec 15–19 rows

- `rotor_lee_yang`, its limits as STATE gives them: "In this field (`Re tr U`) the theorem stops at `SU(2)`: one `SU(3)`
  spin has zeros off the axis"; "It gives no convergence to `ξ`, and the method does not pass to a plaquette of four links."
- **`rotor_gap` (309 theorems):** for `D ≥ 3` components on the torus `(ℤ/L)²`, every `β ≥ 0`, no field:
  `|⟨s_x·s_y⟩| ≤ A e^{−μ d(x,y)}` for every `L` (`rotorGap2D`); `D = 4` is `SU(2)`, the 2D principal chiral model. Proved
  before outside this tree (OpenAI, Ding–Huang–Yang); written here without their Lean. No rate, no transfer-operator gap.
- **`cube_glue` (214 theorems):** 4D `SU(2)`: integrating the links round a face glues a cube's faces to one flux
  (`cube_flux`, through the Bianchi identity); four cubes meet at a face by Clebsch–Gordan; the 4D Wilson partition
  function is an absolutely convergent sum over one flux per face (`flux_sum`). Colour, `SU(N)`: a cube carries one flux
  with weight `1/dim⁴`; `meson`, `no_diquark`, `baryon` (`∫(tr U)³ = 1`); colour conserved mod `N` at every link. The
  allowed patterns are a code on the faces (cubes plus the six wrapped 't Hooft fluxes). **The tetracode:** the record's
  `E₈` is four orthogonal copies of the colour lattice `A₂` glued by the tetracode over `ℤ/3`; `240 = 24 + 8·27`. STATE:
  "nothing follows on `ζ`, on zeros or on the gap".
- **`chemical_potential` (127 theorems):** for `λ = 2√q cosh m` Hartnoll–Yang's gas at `q` is a charged pair of energy
  `(s − ½) log q` and potential `m`, two of OpenAI's Bose modes; **Ramanujan's bound is an imaginary `m`**
  (`ramanujan_iff_imaginary`); the photon `m = ½ log q` condenses at `s = 1` at every prime; the charge's characteristic
  function is the Kerr kernel `κ₊/(1/(2r₊) − Ω₊ cos θ)`; a step `2π/N` of the imaginary potential is the centre of `SU(N)`;
  neutral words have integral electric charge. The Ricci step is the only minimiser of cost plus relative entropy;
  Hawking's law is a Ricci step (`hawking_eq_ricci`). STATE: "Put in: the electric charges, the colour of a flux".
- `kronecker_fill`, `flt_inputs`, `root_fill`, `erh_fill`: 8 of the 24 Fermat inputs are theorems; 16 open, each listed
  (Deuring and the Čerednik–Drinfeld matching, `ssPlaces_finite`, the widths, Hecke commutation on `J₀`, Eichler–Shimura,
  the toric part, Weil for `X_H` mod `ℓ`, the reductions); 46 statements under RH and GRH now unconditional.
- **`queens_kerr` (251 theorems):** `kerr` is the metric in Boyer–Lindquist coordinates; the ergosurface's Gauss curvature
  from the Christoffel symbols integrates to `4π√(1 − (a/M)²)`; **it is the temperature**: `8πr₊κ₊`, `4πT_R/T_L`,
  `4π√(λ² − 4q)/λ` on the hole of `λ`, zero exactly at the Ramanujan edge. The bound for the horizon to embed in Euclidean
  3-space, `a/M ≤ √3/2`, is the photon rung `D ≥ 4`; `rh_iff_horizon_curvature` (a restatement of `rh_iff_corner`).
  STATE: "That metric is the four-dimensional one; `D` is the rung, not a spacetime dimension." `myersPerry n` in `2n + 2`
  dimensions ("its Ricci tensor vanishes numerically", a scratch check). **The two meanings of `D`** (`RungDimension`):
  for even `D` the rung's partner is the extremal hole with `k + 1` equal spins in `D + 2` spacetime dimensions. The hole's
  triple and Beal: STATE: "The hole gives the numbers; that they are the exponents is a reading." The 8D cell's triangle
  `(2, 5, 6)` has the golden ratio as invariant (arithmetic over `ℚ(√5)`, Takeuchi cited). The icosian Hecke operator at 3
  at every level is a half-step family at `q = 9`; Ramanujan at a level from a curve over `𝔽₉` (door, inputs open).
- `openai_ym_port`: OpenAI's Yang–Mills submission and ym_gap, 9,492 modules, building at this pin.
- `hecke_dimension`: Hecke's dimension theorem as four propositions, none proved in general; proved: the rung `q = 3`;
  not finite-dimensional at widths 4, `√N`, `√5` (the golden exchange is multiplication by `exp Reg ℚ(√5)`).
- `selberg_counterexample`: a degree-25 Selberg-class function with zeros off the line (kernel-checked here). STATE:
  **"local roots on the circle and a functional equation do not give the line; the Lee–Yang doors' content is their
  convergence hypothesis."**
- `hurwitz_shtuka`: `D4` is a hypothesis-free one-leg shtuka at every odd prime; `doubling_run`: `ℤ²`, `D4`, `E8`.
  `shell_inertia`: `ShellInertia p` proved at 2, 3, 5, 7. **`global_shtuka`:** the single global shtuka over `Spec ℤ` and ∞,
  "a candidate definition"; STATE: "Weaker than the words: genus data not tied to the lattices (`IsStrict` written, open
  at every rank), legs never leave one class, separate one-leg modifications, class maps not required to commute with
  gluing." `family_nodes`: `UnitaryTransfer` as stated is mis-normalized; "`Twist5040` is real arithmetic content".

### STATE §6–§10

- §6. Open statements off the path: Connes–Consani's Theorems 7 and 11 (published, not formalised); one false as stated
  (`windowRealisation_tower`), one vacuous. **4D Yang–Mills:** "not a statement of this tree"; OpenAI's existence theorem
  claims no gap; the one open statement of `ym_gap` is `WordLossContraction`; proved: the 2D SU(2) gap at every coupling,
  the 4D lattice gap at strong coupling uniform in the volume; open: "a gap at one weak coupling (theirs is above `650000`)
  that does not close as the volume grows, and its transport along their levels".
- **§7, the dag's own negatives:**
  - **"A Gram of level vectors gives values of `L`, not its zeros."** The lattice or Brandt side is the smooth weight `Λ`;
    the Weil form is point masses at the zeros (`Λ′/Λ`). Found four times. Every Hecke or Brandt span carries the prime side
    and not the sign. **By Eichler `ζ` sits only on the photon of a level** (`photon_carries_zeta`); the cusp part carries
    the newforms' `L(f)`. A level's Hecke-Laplacian flow converges to the photon component at every Eichler level.
  - **"The modular surface's Maass and scattering side sees `ζ` on `Re s = 1`, not on the line."** The zeros are the
    resonances at `ρ/2`; squeezing the spectrum toward `½` cannot see RH; the cusp forms do not carry `ζ`; the Lax–Phillips
    margin is indefinite whether RH holds or not. Not built for the Bianchi groups.
  - Prime-built Lee–Yang stages never converge to `ξ`. The stretching step is not an induction over the levels. A photon is
    worth about one level (an exchange rate, not an inequality). The lock: the photon-free minimum is `16/25` of the full
    form's second eigenvalue to `6·10⁻⁴`, the two weakest directions couple to the pole as `4 : 3` ("Measured, not derived").
  - **`log 2, log 3, log 5` as orbital frequencies of a spinning hole** (receipts; "the Kerr formulas are checked against
    the metric"): in four dimensions only 4% above extremal; in six dimensions the equal-spin extremal cell is 0.59% from
    the three frequencies on a stable orbit, at a chance of 3.5%; with unequal spins exact fits exist but "Not distinctive:
    at least 26% and 40% of random number sets fit likewise".
- §9. Where it could move: `ℚ(i)` level 6; other class-number-one fields; the odd sector at level 3 proved; Lee–Yang with
  roots deleted "restates RH with a computable half and is not a mechanism".
- **§10 (2026-11-13), the five kinds of open input:** (1) positivity of `ζ`'s Weil form at every level in some coordinates
  (stopped by the margins `λ(3) = 9.45·10⁻⁴`, `λ(4) ≈ 10⁻⁷`, …); (2) the same for another `L`-function; (3) functions with
  zeros on a line or circle converging to `ξ` ("no sequence built from the primes without the zeros is known to
  converge"); (4) the zeros' location restated ("each hypothesis is RH said again"); (5) arithmetic geometry not in Lean
  (Eichler–Shimura mod `ℓ`, the cascade and curve tower). "As Lean stands the step has no inductive content." The index:
  RH ⇔ the form without its pole term has exactly one negative square on every window span; the square is the pole, along
  `cosh(w/2)`; a Brandt level's pencil has one negative direction, the photon. 3,266 of 3,962 statements were used by no
  route.

### `dag/YM_MAP.md`

- §1. The thesis's claim: one finite operator, the Hecke operator `T_q` on the Brandt module `B(p)` (15 × 15 at 167),
  self-adjoint in the Eichler weights and gapped by Ramanujan–Deligne, `Δ(q) = (√q − 1)²`; RH is its `q = 2` (photon)
  reading, Yang–Mills its `q = 3` (strong) reading; both reduce to one open step, the continuum assembly keeping positivity
  and the gap. OpenAI's submission proves a continuum assembly of that kind for the 4D Wilson theory with no gap; "The
  Brandt side has a gap and no 4D continuum. Nothing in either repository maps one onto the other."
- §2. Four levels to keep apart: the Brandt prime `p`, the Hecke prime `q`, the Weil level `x`, the lattice spacing and
  torus side. The thesis's Born tower ties `p` to `x`; "that tie fails on the thesis's own numbers".
- §3.2. The thesis's Yang–Mills Lean (`Framework/YangMills`, 23 files) has `axiom … : True` placeholders, `native_decide`
  and `sorry`; "none of this enters as is". §3.3: `BrandtUnitary` (no `sorry`, no axiom): the flow `U(t) = exp(−itS)` on
  `ℂ¹⁵`, `frequency_gap` (`3 − |λ| ≥ (√2 − 1)²`), the transfer-matrix evolution at one level.
- §4, the dictionary, column "joined in Lean": finite lattice, "no gauge theory on the Brandt graph"; partition function,
  "integrands only: the Brandt graph is not an `IharaKM.Graph`"; transfer matrix, "no YM transfer operator applied to a
  Brandt object"; positivity, yes (`NNKernel` on the Weil kernel and the Hurwitz crossing weight); the limit, "open on our
  side; theirs proved without a gap".
- §6. Negatives: the Born tower's transfer fails along real Brandt towers; level-167 cusp `L`-functions are not `ζ`; "`ζ`
  is in the photon sector, where Deligne says nothing"; free Brandt levels add nothing.
- §8. The 4D gap: target `JointExistenceWithGap`, one open statement `WordLossContraction` in `ym_gap` (12,102 theorems,
  149 doors; "the number of doors is not progress on the gap"); several of its inputs are refuted for groups with two
  components. "What is missing is `RatioBaseAt`: a gap at one weak coupling that does not close as the volume grows, and
  then its transport along their levels." "The Brandt walks have the gap from Ramanujan, but the step from the walks to
  the `ℤ⁴` lattice is the open class model." §8.7: no statement joins the BSD rank to a 4D gap.

## Not read

`dag/ROUTES.md` §2 past its head (the 693 doors, one by one) and §3–§4; `LIVE_PROOF.md`; `dag/INVENTORY.md`;
`compute/INDEX.md` and every receipt; every folder's `NOTES.md` and reading file; `paper/`; `docs/`; the Lean of every
module not listed under "Read". Every statement name in the appendix is as STATE gives it and was not opened in Lean unless
listed above.
