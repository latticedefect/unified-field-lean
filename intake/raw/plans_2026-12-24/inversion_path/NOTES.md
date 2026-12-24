# inversion_path: one inversion, from Turok's sheet swap to the codes and to abc, Beal and Schanuel

Tom, 2026-12-24: "Write joins and hub / J1 to J6, the path theorem, then the inversion hub on the overview page". Then,
on seeing the hub: "why isn;t beal, and abc schenel intergrated into any of this we did a ton of work on that", "please
don't tell me its in temp and have been lost". Then: "I thought we had the frey curve 167 is just one level its nice because
we see the naked sqrt5 frobieus, also you should check this out.. there is something werid with degree 25 and every 5
after.. might be linked here", with the link `https://hexagonmath.org/2612.03876v1`.

The joins J1 to J11 are the ones listed in `dag/plans/2026-12-23_physics_maths_diagnostic.md` §0.1. This folder writes J1
to J6, the theorem that states the path, and the joins that put the abc, Frey, Beal and Schanuel work on the same path.

## Where the Lean is

`Vendor/Whole/Dec24/InversionPath/`, namespace `RH.InversionPath`, written in the tree (nothing was moved from here):

| module | theorems | what it joins |
|---|---|---|
| `HoleJoin.lean` | 10, 1 def | J1, J2, J4 |
| `SheetStep.lean` | 7 | J3 |
| `CodeJoin.lean` | 2 | J5 |
| `TwistJoin.lean` | 22, 3 defs | J6 |
| `ArithJoin.lean` | 18, 2 defs, 1 instance | Frey, abc, Beal, the phases |
| `EveryLevel.lean` | 6 | the sheet swap and the Frey curve at every odd prime |
| `Degree25.lean` | 21 | the degree-25 local factor, the fifth roots of unity, the `E8` fold, the golden plane at 167 |
| `Nodes.lean` | 17, 4 defs | the degree-25 function's nodes against the `E8` shells, the fold and a cut-and-project set |
| `Tower.lean` | 8 | the fivefold block glued to itself, `5, 25, 125, …`; the degree-25 factor as the second level; `RH.IcosianTower` |
| `Gluings.lean` | 26, 10 defs | the tower's fifth root against the Turyn twist; the fivefold turn as a Turyn twist |
| `Copies.lean` | 4, 1 def | the same gluing with `n` copies of `E8`: rank 32 and every `8n` |
| `FourCorners.lean` | 48, 18 defs, 1 structure | four copies on the corners of a plaquette: `E8` from four planes, rank 32 from four `E8`, every level; the fluxes of four cubes at a face |
| `Path.lean` | 2 | `turok_rung`, `inversion_path` |

Each built with `lake build Vendor.Whole.Dec24.InversionPath.<File>` under the memory guard
(`intake/raw/plans_2026-12-23/alpoge_zeros_port/tools/sysguard.sh`, lowest available memory 10.0 GB; the rules' `admit.sh`
is not at the path they give). `Axioms.lean` here prints 159 of the 191 theorems (`axioms.out`): 149 on
`[propext, Classical.choice, Quot.sound]`; `frey_swap`, `phi2_symm`, `weight_integral_dvd`, `degree25_unique`,
`fifth_power_not_twist`, `twice_mono` on `[propext, Quot.sound]`; `toF8_bijective`, `turyn_twist_negates`, `mem_twice`,
`pairs_coord` on `[propext]`. No `sorry`, no `native_decide`; the finite checks are
`decide +kernel`.

## J1 to J6

- **J1, the two holes are one** (`kerrRp_eq_rp`, `kerrRm_eq_rm`, `rung_eq_photon_hole`, `rung_horizons_kerrDelta`). The
  code chain's hole (`RH.OpenAIERH.Tensor.kerrRp`, `kerrRm`, `rungMass`, `rungSpin` of `DoublingChain`, which restates
  Kerr with Mathlib only) is `RH.KerrComplexTime.rp`, `rm`; the rung `p + 1` is the hole of mass `(p + 1)/4` and spin
  `√p/2`; and its horizons are zeros of `RH.HeckeHoles.kerrDelta`. By unfolding.
- **J2, Turok's swap is the inversion** (`kerr_inversion`, `turok_swap_is_inversion`). Two distinct zeros of
  `kerrDelta M a` are exchanged by `r ↦ a²/r`. The two turning points of Turok's Friedmann polynomial `turning λ κ r`,
  halved, are the two horizons of the hole `M = 3κ/(4λ)`, `a = √(r/λ)/2`, exchanged by that inversion, and their ratio
  and its inverse have the same Turok `x`.
- **J3, the swap is a step of the Brandt graph** (`sheet_swap_brandt_step`, `sheet_step_1728`, `sheet_step_zero`). Over
  `𝔽₁₆₇²`: if the time torus has `jSn x = jss i` then the sheet-swap quotient has `jTurok x = jss k` with
  `brandt167 i k ≥ 1`. From `RH.SheetSwap.sheet_quotient_isogenous`, `RH.SupersingularJ.phi2_root_iff`, `rt_mem`,
  `brandt_eq_T2`. Two instances: `x = 0` (the self-loop at `j = 1728`) and `x = 3` (`j = 54000` to `j = 0`).
- **J4, the hole is the character table of the inversion** (`horizon`, `inversion_shift`, `hole_shift`,
  `hole_rows_are_characters`, `hole_is_inversion_character`). On the labelled horizons of a rung the inversion is the
  shift `x ↦ x + 1` of a bit; the rows of `Tensor.hole` are exactly the functions the shift multiplies by a sign.
- **J5, the cube's character matrix is the code tensor** (`codeMat_eq_code`, `codeMat_eq_tpow`):
  `RH.CodeHodge.codeMat m = Tensor.code ℝ m = tpow (hole ℝ) m`, by `rfl` and `code_eq_tpow`. It joins `TwoSheets`
  (`qr7_eq_cube`, `golay_swap`, the door `riemannHypothesis_iff_golayLock`) to the tensor chain.
- **J6, the Turyn twist is inversion in `𝔽₈` and its transform is Kloosterman** (`toF8`, `toF8_mul`, `toF8_inv`,
  `traceDual`, `walshZ_inv8_eq_kloosterman`, `twist_row_counts`, `twist_row_spectrum`, `golay_twist_counts_points`,
  `golay_twist_hasse`, `twist_is_kloosterman`). `toF8 : Fin 8 → TwistLadder.F8` is a bijection carrying `Turyn.pmul`
  to the product and `inv8` to the inverse. For `u ≠ 0`,
  `walshZ inv8 u v = kloosterman 3 (toF8 (traceDual u) * toF8 (traceDual v))`, where `traceDual` relabels the bit
  characters to the trace characters. So each coefficient of the Golay twist is one less than the number of points of
  `y² + y = x + a/x` over `𝔽₈`, and `(walshZ inv8 u v − 1)² ≤ 4 · 2³`.

## The arithmetic on the path (`ArithJoin.lean`)

Searched before writing (the whole repository, `--include='*.lean' --exclude-dir=.lake`, and the notes, `dag/STATE.md`,
`git log`): `schanuel`, `\bbeal`, `abc|Szpiro|Frey|radical`. Found, all tracked in git, none in a scratchpad:

- abc: OpenAI's proof in `Ports/OpenaiErh/OAI/NumberTheory/ABC/` (306 files), `RH.AbcRow` (`Vendor/Whole/Dec14/AbcRow/`),
  `RH.AbcEffective`, `RH.AbcSubspace`, `AbcFormalConjectures`;
- Frey: `RH.FreyStitch` (`Vendor/Whole/Dec14/FreyStitch/`, 9 modules, 142 theorems), `RH.FreyCollapse`;
- Beal: OpenAI's proof in `Ports/OpenaiErh/OAI/NumberTheory/Beal/` (655 files), `RH.BealBridge`,
  `RH.QueensKerr.HoleTriple`;
- Schanuel: `RH.PhaseIndependence` (`Vendor/Dec13/PhaseIndependence.lean` through unit 64, the node theorems
  `Theorems/Thm_RH_PhaseIndependence_*`, `Vendor/Whole/Dec13/PhaseIndependence/`, 128 theorems). OpenAI's four
  transcendence statements are named hypotheses there (`OAISchanuel`, `OAILogIndependence`, `OAIPiPrimeLogs`, `OAIEPi`);
  their proof of Schanuel is not in the tree as a theorem (`grep -rnE '^theorem schanuel'` finds none; the port holds
  `Transcendence/Schanuel/` pieces that other theorems of the cone use).

Why it was not on the path: the overview drew abc, Frey and Beal as one box with one link, to ζ; `RH.PhaseIndependence`
was in no area of the overview at all; and no theorem tied the Frey curve to Turok's modulus.

What ties it: `RH.SheetSwap.curves_isogenous` says the sheet-swap quotient of the time torus is Legendre's curve at the
modulus, and `RH.FreyStitch.legendreCurve_eq_freyAB` says Legendre's curve at `t` is the Frey curve `E_{1,−t}`. The joins:

- **The Frey curve is the sheet quotient** (`frey_ne`, `frey_j`, `frey_modulus_ne`, `frey_is_sheet_quotient`,
  `frey_time_torus`, `frey_swap`). For an elliptic Frey curve `y² = x(x − A)(x + B)` over a field,
  `j = jLegendre (−B/A)`; `Φ₂(jSn (turokX (−B/A)), j) = 0`; `turokX (−A/B) = turokX (−B/A)`; exchanging `A` and `B`
  fixes `Δ` and `c₄`. So the triple `A + B = C` is a modulus of Turok's universe and the swap `m ↦ 1/m` is `A ↔ B`.
- **A triple on the Brandt graph** (`frey_5_27_elliptic`, `abc_triple_step_167`). For `5 + 27 = 32` over `𝔽₁₆₇²`: the
  time torus of the modulus `−27/5` is cell 0 (`j = 1728`), the Frey curve is cell 1, `brandt167 0 1 = 2`. The record's
  quick test (`../../plans_2026-12-14/frey_stitch/scratch/deuring_check.out`) had 167 as a supersingular prime of this
  triple. Hand computation before the kernel check: `−27/5 = 28`, `turokX 28 = 36`, `jSn 36 = 58`, `jLegendre 28 = 89`
  in `𝔽₁₆₇`. Not written: `3 + 125 = 128`, whose Frey curve has `j = 112`, cell 9, by the same hand computation.
- **The Frey curve's hole** (`matterRp`, `matterRm`, `matter_inversion`, `matter_conj`, `frey_hole_inversion`). For any
  Hecke value `a` at `q` with `a² ≤ 4q` the points `(√q/2) e^{±iθ}`, `θ = heckeAngle a q`, are the zeros of
  `r² − 2(a/4) r + (√q/2)²`, exchanged by `r ↦ (√q/2)²/r` and by complex conjugation
  (`RH.PhaseIndependence.satake_add`). At a prime of good reduction the Frey curve is such a hole with `a_p² < 4p`
  (`RH.FreyStitch.freyAB_matter`), its horizons adding to `a_p/2`.
- **abc does not see the swap** (`abc_height_inv`). Alpöge's `logarithmicRadical` and `absoluteLogHeight` of `x⁻¹` are
  those of `x`, for rational `x ≠ 0, 1` (`RH.AbcRow.logarithmicRadical_rat`, `absoluteLogHeight_rat`). The radical is
  also fixed by `x ↦ 1 − x`; the height is not (`3/2` and `−1/2`), so the inversion is the one of the six that fixes both.
- **The cold hole** (`cold_kerr_fixed_point`). `RH.QueensKerr.mpKappa 0 R a = (R − a²/R)/(2(R² + a²))`, zero exactly when
  `a²/R = R`. `RH.QueensKerr.hole_triple` puts the cold point in `2k + 4` dimensions at `a²/R² = 2k + 1`, and
  `triple_solution_iff` (Beal's theorem) reads `k, k + 1, 2k + 1` as exponents. That reading is `HoleTriple`'s; for
  `k ≥ 1` the horizon equation is not a quadratic, and no inversion exchanging two horizons is stated there.
- **The phases** (`touch_inversion`, `prime_touch_inversion`, `golden_inversion`). The inversion negates
  `RH.TouchStep.touch`; at the rung of a prime the two phases are `±½ log p` (`touch_prime`); `φ − φ⁻¹ = 1`.
- **The Frey angles** (`frey_angle_hyps`, `frey_angles_linearIndependent`, `frey_angles_of_logIndependence`). At
  distinct primes `pⱼ` where the Frey curve of `A, B` is elliptic and `pⱼ ∤ a_{pⱼ}`, the Hecke angles of the traces and
  `π` are `ℚ`-linearly independent (`RH.PhaseIndependence.heckeAngles_linearIndependent` with `freyAB_matter`), and
  algebraically independent under `OAILogIndependence`. `RH.FreyStitch.apOfModel_freyAB_dvd_iff` says `p ∣ a_p` exactly
  at the zeros of Deuring's polynomial, so the excluded primes are the supersingular ones.

## Every level (`EveryLevel.lean`)

Tom: "I thought we had the frey curve 167 is just one level". The tree had it; the two halves were not joined. In the
FLT tree: `ModularCurve.mem_ssJSet_of_mem_roots_fibrePoly` (algebraically closed `κ` of characteristic `q`, a prime
`ℓ ≠ q`, any `ModularPolynomialData ℓ`: a root of the fibre at a supersingular `j` is supersingular),
`ModularPolynomialData.phi_eq_phiTwo` (at `ℓ = 2` the polynomial is the explicit `phiTwo`),
`exists_modularPolynomialData_evalSymm`, `ssJSet_eq_ssJSetHasse`, `ssJSetHasse_eq_image_legendreJ`. None of them is in
`dag/graph.jsonl` (the FLT tree's theorems are not statements of the graph), which is how I missed them when I wrote
that the step was proved at 167 only.

- `fibrePoly_phiTwo_eval`: `(fibrePoly phiTwo j).eval y = RH.SheetSwap.phi2 j y`. The two forms of `Φ₂` in the tree are one.
- `ss_of_phi2`, `sheet_swap_ss_iff`: in characteristic `q ≠ 2`, `jSn x ∈ ssJSet q K ↔ jTurok x ∈ ssJSet q K` for `x ≠ 4`.
  This is J3 with no level.
- `frey_ss_iff_time_torus`: the Frey curve of `A, B` is supersingular exactly when the time torus at `−B/A` is.
- `ss_cells_are_frey`: `ssJSet q K` is the set of `c₄³/Δ` of the Frey curves `E_{1,−t}` at the roots `t` of
  `Polynomial.deuringPolynomial q`. Every cell of every level is a Frey curve.

167 is then one level, the one where the tree also has the fifteen cells, the Brandt matrix, the Frobenius swap and the
golden plane listed (`RH.SupersingularJ`, `RH.Connect.BrandtGolden`).

## Degree 25 and the fives (`Degree25.lean`)

The paper is the one the record read on 2026-12-19 (`../../plans_2026-12-19/selberg_counterexample/NOTES.md`): A.
Henriksson, hexagon:2612.03876v1, a degree-25 function in the Selberg class with zeros off the line; its Lean is in the
tree (`Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull`, namespace `SelbergZeros`). Read again here, the PDF
end to end. The paper gives no reason for 25 and has no `√5`.

Where its fives come from (my reading of its inequalities; quick test
`../../plans_2026-12-19/selberg_counterexample/scratch/fives.py`, `fives.out`, not a receipt):

- Lemma 6.1 proves primes in `(x, x + x^θ]` when `ζ` has no zero right of `½`, by a second difference `h²/4` against an
  error `x^{1+σ}` with `σ > ½`. So `θ > ¾`, and the first `1 − 1/k` past `¾` is `4/5`: `k = 5`.
- Lemma 2.1's bound is uniform in the radius when the weight is `w = d(1 + 1/k)/2 = 3d/5`; it converges when
  `w > (d + 3)/2`, that is `d > 15`. Every other five (`n^{−3/5}`, `r^{−15}`, `N^{−5}`, `p^{−69/5}`, `N^{64/5}`) is `k` or `w`.
- With `w` an integer the degrees are the multiples of 5 above 15: 20, 25, 30, 35, …; with odd dimension, where the
  sphere's Fourier transform has a polynomial amplitude, 25, 35, 45, …; with the paper's block (`N⁹` primes above `N¹⁶`,
  which needs `16 < d < 32`), 25 alone. That is "degree 25 and every 5 after" as the paper's own bookkeeping gives it.

What is proved here, on the local factor (`SelbergZeros.P t X = 1 − tX − X²⁴(X − t)`):

- `selberg_generic_factor`: `P 0 X = (1 − X)(X² + φX + 1)(X² − φ⁻¹X + 1)(X²⁰ + X¹⁵ + X¹⁰ + X⁵ + 1)` (`phi5_golden`). The
  generic local factor carries the fifth roots of unity, two Hecke quadratics `X² − λX + 1` with `λ = −φ` and `λ = φ⁻¹`.
- `golden_trace_poly`: both `λ` are roots of `λ² + λ − 1`. `RH.Connect.BrandtGolden.brandt_golden_poly_gold1_vendored`,
  `…gold2_vendored`: `brandt167² + brandt167 − 1` kills both golden vectors. The same quadratic, at `q = 1` in the local
  factor and as the Hecke operator `T₂` on the golden plane at 167.
- `golden_root_pow`, `golden_divides_iff`: the two golden quadratics divide `1 − X^d` exactly when `5 ∣ d`.
- `turokX_exp`, `turokX_root_of_unity`, `turokX_fifth`: Turok's `x` at the modulus `e^{2iθ}` is `4cos²θ`; at `e^{2πi/n}` it
  is `RH.HornWick.Cusp.ladderS n`; at a fifth root of unity it is `φ²`. So the roots of the degree-25 local factor, read
  as moduli of the two-sheeted universe, are finite-order points of the ladder, and its fifth roots of unity are the
  golden rung.
- `SelbergZeros.P_reciprocal` (theirs): `X²⁵ P t (1/X) = −P t X`. Every local factor's roots are closed under the inversion.
- `golden_frobenius_family`: `(X² + φX + q)(X² − φ⁻¹X + q) = X⁴ + X³ + (2q − 1)X² + qX + q²`: the fifth cyclotomic
  polynomial at `q = 1`, the golden plane's two Hecke quadratics at `q = 2`.
- `degree25_golden`: the conjunction.

**The `E8` quasicrystal** (Tom: "this is the e8 quasicrstyal the noding"). The tree has the fold: `Vendor/Nov01/E8Fold.lean`
(Tom there: "so order 5 is when the e8 nodes bunch together"), `Vendor/Nov01/E8Arithmetic.lean`,
`Vendor/Whole/Nov18/H4Fold/H4Fold.lean`. With `C` the Coxeter element of `E8`, of order 30: `C⁶` has order 5 and
`1 + C⁶ + C¹² + C¹⁸ + C²⁴ = 0`; `G = C⁶ + C²⁴` has `G² + G − 1 = 0`; its `1/φ` and `−φ` eigenspaces are the two 4-spaces of
the Elser–Sloane cut-and-project; the roots fall into 48 pentagons; `C = C²⁵ · C⁶`, the order-6 part times the order-5
part. Joined here:

- `fold_of_golden_root`: a root `X` of `X⁴ + X³ + X² + X + 1` is a root of `P 0`, and `λ = X + X⁴` has `λ² + λ − 1 = 0` and
  `X² − λX + 1 = 0`. The middle statement is `RH.Connect.E8Arithmetic.golden_of_cyclotomic_five_vendored`, the lemma
  that folds the Coxeter element, applied to `X`.
- `e8_fold_in_local_factor`: `1 − (C⁶)²⁵ = 0` (the order-5 part of the Coxeter element is a root of the degree-25 local
  factor), `C = C²⁵ · C⁶`, `Φ₅(C⁶) = 0`, `G = C⁶ + C²⁴`, `G² + G − 1 = 0`.

So the same order-5 object, `Φ₅` folded to `λ² + λ − 1`, is in three places as proved statements: the `E8` Coxeter
element (the quasicrystal's fivefold symmetry), the generic local factor of the degree-25 function, and `T₂` on the
golden plane at 167.

**Is the paper's five forced by it? Checked: no.**

- Their Lean has no root of unity, cyclotomic polynomial, `√5` or golden ratio: `grep -ciE
  'rootsOfUnity|IsPrimitiveRoot|cyclotomic|goldenRatio|sqrt 5|√5'` on `SelbergZerosFull.lean` gives 0. The proof uses of
  the local factor only that its roots have modulus one and that the `X`-coefficient of `1/P_t` is `t`.
- `fives.py`, second part: every exponent inequality of the paper as a function of `(d, w)`, at its `k = 5`, block and
  box. All hold at `(25, 15)`, `(26, 15)`, `(27, 16)`, `(29, 17)`, `(30, 18)`, `(31, 18)`. Below 25 the only failure is
  the printed constant `δ = 2⁻¹³` (`(d − 2)w/d ≥ 13`), which has slack; `28` fails `dσ < w` at the right edge of the box;
  from 32 the block `N¹⁶` fails `pq > Y`. The paper's printed exponents `−5/2`, `−15/4`, `−16/5` are reproduced at
  `(25, 15)`.
- So by the paper's own inequalities the construction runs at degrees 27, 29, 31, whose generic local factor `1 − X^d`
  has no fifth root of unity (`golden_divides_iff`). The fold is in the degree-25 factor; it is not what makes the zeros
  leave the line.
- In Lean, the arithmetic: `first_exponent` (`3/4 < 1 − 1/k ⟺ 5 ≤ k`), `weight_window` (`w = d(k+1)/(2k)` exceeds
  `(d+3)/2` iff `d > 3k`), `weight_integral_dvd` and `integral_weight_carries_roots` (an integer uniform weight forces
  `k ∣ d`, and then the primitive `k`-th roots of unity are roots of `1 − X^d`), `degree25_least` (25 is the least odd
  degree with an integer weight in `((d+3)/2, 3d/5]`), `degree25_unique`. These are statements about the numbers; that
  they are the paper's numbers is my reading of its Lemmas 2.1, 2.2, 5.1, 6.1 and Proposition 5.2.

What this says for the record: a function can carry the quasicrystal's golden local factor at almost every prime, with
unit-circle roots and a functional equation, and have zeros off the line. The golden plane at 167 has the same quadratic
with the Hecke algebra around it. No statement here derives the degree-25 function from level 167 or from `E8`.

The comparison of the paper's nodes with the `E8` shells and a cut-and-project set is the next section.

## The nodes against the `E8` shells and a cut-and-project set (`Nodes.lean`)

Tom: "Test the nodes", "Compare the nodes n^(1/25)／N² with the E8 shells and a cut-and-project set". Quick test
`../../plans_2026-12-19/selberg_counterexample/scratch/nodes.py`, output `nodes.out` (not a receipt; exact integers for
the matrices, read from `Definitions/Def_RH_Lattice_E8Arithmetic.lean`; 50-digit decimals for the radii), and Lean.

The paper's nodes are `r_n = n^(1/25)/N²` at the `n` with `a(n) ≠ 0`; below `Y = N²⁵` those are `n = k²⁵` (`k < N`,
coefficient 1) and `n = p k²⁵` (`p` one of the `N⁹` primes just above `N¹⁶`, coefficient −1) (its Proposition 5.2). In
units of `h = 1/N²`:

| | the paper's nodes | `E8` shells | projected `E8` (the fold) | a cut-and-project set (Fibonacci chain) |
|---|---|---|---|---|
| law of the radii | 25th power is `n`: one node per unit of volume of `ℝ²⁵` (`node_volume`) | square is `2m` | square is `(b + φa)/√5`, `a = ⟨v,v⟩`, `b = ⟨v,Gv⟩` integers | `m + nφ` with `m − n/φ` in a window |
| ratios | `p^(1/25)`; `p^(2/25)` irrational, of degree 25, not in `ℚ(√5)` (`node_irrational`, `node_ratio_not_quadratic`, `node_ratio_not_golden`) | squares rational | in `ℚ(√5)`: `1 ± √5/5` on the roots; `0.2111, 1.1056, 2, 2.8944, 3.7889` on norm 4 (measured) | in `ℚ(√5)` |
| least gap | none: a node `p^(1/25)k` within `1/(n+1)` of an integer node for some `k ≤ n` (`nodes_accumulate`); measured `2.5e−2, 8.2e−3, 3.9e−4, 7.3e−5, 8.8e−6` at `K = 10 … 65536` | `√(2m+2) − √(2m)`, decreasing | | `φ` (two gap lengths `φ, φ²`) |
| below `Y`, `N = 2` | one node at `1`, 512 at `1.55833 … 1.56355`, 512 distinct gaps, least `1.8e−6` | | | |
| below `Y`, `N = 3` | nodes at `1, 2`, 19683 at `2.020029 … 2.020675`, least gap `3.7e−9` | | | |
| multiplicity | 1 at `k²⁵`, −1 at `p k²⁵` | `240 σ₃(m)`: 240, 17520, 181680 at `m = 1, 4, 9` | 120 + 120 on the roots; 120, 600, 720, 600, 120 on norm 4 (measured) | 1 |
| in logarithm | `(Σ_p v_p(n) log p)/25` (`node_log`) | `½ log 2 + ½ Σ_p v_p(m) log p` | | |

What does not match. Scaled so that the node `h` is the shell `m = 1`, the node `kh` is the shell `m = k²` (`node_power`)
and no node `p^(1/25)kh` is a shell (`p^(2/25)k²` is irrational; `2.4284`, `9.7136` at the first block prime of `N = 2`).
The nodes are not the radii of the fold either: its squared radii lie in `ℚ(√5)` and `p^(2/25)` satisfies no rational
quadratic.

As a set of radii the nodes are not a cut-and-project set: such a set is uniformly discrete, and `nodes_accumulate` gives
nodes arbitrarily close. The shells' radii `√(2m)` are not uniformly discrete either; the variable in which a lattice's
shells, and the fold's, are uniformly discrete is the squared radius. In that variable the nodes are `k²` and
`p^(2/25)k²`; their differences contain every odd integer `m` and every `p^(2/25)m`, which come arbitrarily close because
`p^(2/25)` is irrational (`node_irrational`, Dirichlet), so the set of differences is not uniformly discrete and the nodes
are not a Meyer set (this step is an argument, not in Lean). The variable in which the nodes are uniformly discrete is
the 25th power, where they are integers: in its own variable, volume, the node set is a subset of `ℤ`.

What does match, and it is the cyclotomic one.

- `e8_two_copies_of_phi5`: with `M = C⁶`, the vectors `α₁, Mα₁, M²α₁, M³α₁, α₂, Mα₂, M²α₂, M³α₂` (`α₁`, `α₂` the first two
  simple roots) are a `ℤ`-basis of `E8` (`foldBasis`, inverse `foldBasisInv`), and in it `M` is `phi5Block`: two copies of
  the companion matrix of `X⁴ + X³ + X² + X + 1` (`phi5Block_blocks`, `phi5Companion_cyclic`). So `E8` is free of rank two
  over `ℤ[ζ₅]` with `C⁶` as `ζ₅`: the lattice of the quasicrystal is two copies of the module whose polynomial is the
  golden part of the degree-25 local factor (`selberg_generic_factor`). Found by the quick test (determinant 1 at the
  first pair of simple roots tried), then checked by the kernel.
- In logarithm both node sets are the image of the exponent lattice of the primes under one linear form, with slope
  `(log p)/25` for the nodes and `(log p)/2` for the shells, injective because the prime logarithms are independent
  (`RH.PhaseIndependence.log_primes_linearIndependent`). That is a lattice and an irrational projection, the scheme of a
  cut-and-project set, with one dimension per prime and no bounded window: the record's quasicrystal (B) of
  `intake/raw/research/notes/2026-10-24_quasicrystal_strand.md` (the logarithms of integers), not (A) (Elser–Sloane).
- The nodes are multiplicative (`node_mul`), and the 25 in `n^(1/25)` is the degree of the local factor `1 − X²⁵` whose
  golden part is `Φ₅`.

So: the radii do not line up with `E8`'s, shells or fold; the modules do. The degree-25 function's local factor and the
`E8` lattice carry the same `ℤ[ζ₅]`, once and twice.

Cited, not proved here: a cut-and-project set has a dense set of Bragg peaks, while a measure equal to its Fourier
transform with locally finite support has locally finite spectrum (Meyer; Lev–Olevskii), so the paper's measure is not
the comb of a cut-and-project set on that ground as well. Not done: the nodes above `Y`, where the coefficients come
from a fixed point and are not explicit; whether the icosian quasicrystal's own radii satisfy a volume law in `ℝ⁴`.

## The fractal lattice: one block glued to itself (`Tower.lean`)

Tom: "its glued copies of it come one", "its a fractal latitice is this really not obvious". He is right, and the
sections above report it as separate matches when it is one object. In plain terms:

- **The block.** A fivefold turn: four dimensions, the polynomial `Y⁴ + Y³ + Y² + Y + 1`, the turn and its reverse adding
  to `1/φ` or `−φ`.
- **Gluing.** Five copies of a level, joined by a fifth root, make the next level: `1 − X^(5^(n+1))` is `1 − X^(5^n)` times
  the block at `Y = X^(5^n)` (`layer_factor`). So `5, 25, 125, …`, the same step each time.
- **The golden pair is at the bottom of every level** (`golden_pair_every_layer`): for a primitive `5^(n+1)`-th root of
  unity `ζ`, `Y = ζ^(5^n)` is a fifth root of unity and `Y + Y⁴` is a root of `λ² + λ − 1`.
- **The degree-25 local factor is the second level** (`selberg_factor_layer`): the fixed direction, one block, and five
  more glued by a fifth root. `25 = 1 + 6 · 4` (`tower_blocks`, `six_blocks`): six blocks, the count of three copies of
  `E8` at two blocks each.
- **`E8` is two blocks** (`e8_two_copies_of_phi5`) **and is its own image at the golden scale** (`e8_inflation`:
  `G(G + 1) = 1` for `G = C⁶ + C²⁴`, so `G`, which scales one four-space by `1/φ` and the other by `−φ`, maps the lattice
  onto itself).
- **The tree already has this tower as fields**: `RH.IcosianTower` (`Vendor/Whole/Nov21/IcosianTower/`; Tom, 2026-11-21:
  "it's the icosian work is Iwasawa towers"), the cyclotomic `ℤ₅`-tower of the icosians over `ℚ(√5)`, with
  `towerRung_succ` (the next layer is the fifth rung of the one below) and `two_order` (2 is a primitive root modulo
  every power of 5). `frobenius_two_order` reads the latter: on the level of degree `5^n` the Frobenius of 2 has order
  `5^n`, the full cycle. At `n = 2` that is a cycle of 25 steps, with Euler factor `1 − X²⁵`.

So the degree-25 function's local factor is the Euler factor, at a prime that runs the full cycle, of the second level
of the tree's own icosian tower. Classical, cited, not in Lean: the zeta function of that level (the cyclic field of
degree 25 inside `ℚ(ζ₁₂₅)`) is the product of the 25 Dirichlet `L`-functions of its characters; its Euler factor at `p`
is `1 − X²⁵` when `p` runs the full cycle, which is four primes in five, and `(1 − X⁵)⁵` or `(1 − X)²⁵` at the others.
The paper's function has `1 − X²⁵` at every prime below its cutoff except its chosen block. In that reading the paper
takes the second level of the tower and erases which primes split; the real level keeps that, is a product of Dirichlet
`L`-functions, and its zeros are on the line by the tree's proved GRH root. What differs between the two is the
gluing across primes.

`fractal_tower` is the conjunction, and a conjunct of `inversion_path`.

The two gluings are compared in the next section: the fifth-root map is not the Turyn twist, and the fivefold turn is
a Turyn twist. The identification
of the Euler factors with the tower's zeta function is the classical statement above, not a theorem here.

## The two gluings compared (`Gluings.lean`)

Tom: "Compare the gluings", "Test whether the tower's fifth-root gluing is the Turyn twist, in Lean".

**Answer.** As a map, no: the fifth-root map of the tower is not the Turyn twist. As what it does, yes: the fivefold
turn the tower is built on is a Turyn twist, and three copies of `E8` glued by it give the same kind of lattice the
tree's twist gives. Of the commuting parts of `E8`'s rotation it is the only one that does.

In plain terms. The tree glues three copies of `E8` by `(a, b, x) ↦ (a + x, b + x, a + b + x)`, with `a, b` in a
doubled copy `A` of `E8` and `x` in a moved copy of it (`RH.Turyn.leech_from_three_E8`; the move there is four
reflections, `s₅s₃s₁s₀`, found by Sage). Reading that proof, the only things it asks of the move are: it is a symmetry
of `E8`, and `A` and the moved copy share nothing beyond `2E8`. So the test is whether the fivefold turn `C⁶` has that
property.

- `fifth_power_not_twist`, `turyn_twist_negates`: the fifth power on the 25th roots of unity, `x ↦ 5x` on exponents, is
  five-to-one; the code's twist `inv8` is a bijection, its own inverse, and negates the exponent in `F₈`. Different maps.
- `IsTurynTwist`, `inf_of_cert`, `glued`, `glued_even`, `glued_min`: the tree's argument with the twist as a parameter.
  For any symmetry of `E8` with `A ∩ g(A) = 2E8` the glued lattice is even and has no vector of norm below 4.
  `tree_twist_isTurynTwist`: the tree's own twist is one.
- **`fiveTurn_isTurynTwist`, `leech_from_fivefold_turn`**: with `C` the tree's `coxE8`, `KF = KA (C⁶)ᵀ` (`KF_eq`); `C⁶` is
  a Turyn twist (certificate `certMF`, checked by the kernel); the lattice
  `{(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ C⁶(A)}` with `¼ u · u'` is isometric to `ℤ²⁴` with the even form `gluedG` of
  determinant `±1` (`glued_gram`, `glued_inv`, `glued_U`), and has no roots. These are exactly the properties the tree
  proves for its own twist; by Conway's theorem (cited in `Turyn.lean`, not proved) each is the Leech lattice.
- **`order_three_not_turynTwist`, `order_six_not_turynTwist`**: `C¹⁰` and `C⁵` are not Turyn twists: `A` and its image
  share a vector outside `2E8` (explicit witnesses).

Quick test `scratch/turyn_twist.py`, output `turyn_twist.out` (not a receipt; the tree's matrices, exact integers): for
every power `C^k`, the rank modulo 2 of `KA` stacked on `KA C^k`. It is 8, the Turyn condition, at
`k = 1, 2, 3, 6, 9, 12, 13, 14, 16, 17, 18, 21, 24, 27, 28, 29`, and below 8 at every multiple of 5 and at
`4, 7, 8, 11, 19, 22, 23, 26`. So every power of the fivefold part (`6, 12, 18, 24`) works; the order-3 part
(`10, 20`), the order-6 part (`5, 25`) and `C¹⁵ = −1` do not; and no power with trivial fivefold part works. The tree's
own twist has rank 8, as it must. `scratch/gen_gluings.py` computes the matrices the Lean file states; the kernel
checks each. A first version of the rank routine counted repeated rows twice and gave a wrong table; the table above is
from the corrected routine, and the Lean statements do not depend on it.

Not shown: an explicit isometry between the lattice glued by the fivefold turn and the tree's `leechT` (both are Leech
by the cited theorem); whether the fivefold turn can replace `inv8` in the code (Golay) version of the gluing; why the
fivefold part works and the order-3 and order-6 parts do not (modulo 2 the fivefold turn makes `E8/2E8` a plane over the
field with 16 elements and `A/2E8` is not a line of it; I have not turned that into a statement).

## More copies: 24, 32, every `8n` (`Copies.lean`)

Tom: "and 4 is 32 is this the higher fractcal of the plaquesst".

In plain terms: yes, the same gluing takes a fourth `E8` and gives rank 32, and goes on to every number of copies.

- `gluedN n K`: `n` copies of `E8`, blocks `aᵢ + x`, each `aᵢ` in the doubled copy `A`, `x` in the twisted copy, the `aᵢ`
  adding into `2E8`. For three copies this is the tree's `(a + x, b + x, a + b + x)`.
- `gluedN_even`, **`gluedN_min`**: for any Turyn twist and any `n ≥ 3` the glued lattice is even and has no vector of norm
  below 4. `four_copies_fivefold`: four copies with the fivefold turn, rank 32, even, no roots.
- `turyn_map_det`: the plain map `(a₁, …, x) ↦ (a₁ + x, …, a₁ + ⋯ + x)` has determinant `−1` on three blocks and `−2` on
  four (`2 − n` in general, quick test). Three is the only count at which the plain map is already complete; from four on
  the vectors of `2E8` have to be put in, which `gluedN` does by asking only that the `aᵢ` add into `2E8`.
- Quick test `scratch/copies.py`, `copies.out` (not a receipt): with the fivefold turn, for `n = 2, 3, 4, 5` the glued
  lattice has rank `8n`, determinant 1 and is even. Unimodularity at `n = 5` is from this test, not in Lean (at `n = 3`
  it is `leech_from_fivefold_turn`, at `n = 4` it is `four_e8_lattice`, next section). At `n = 2` the lattice has roots (`(r, r)` for a root `r` of `E8`), which is why the
  theorem starts at three.

So the ladder of this gluing is `8, 16, 24, 32, 40, …`: `E8`; two copies, with roots; three copies, the rootless rank 24;
four copies, a rootless even lattice of rank 32; and so on. The tree's own rank-32 statements are a different pair of
lattices (`rank32_lattices_not_isometric`: Construction A of `RM(2, 5)` and of the quadratic-residue code at 31, both
with vectors of norm 2 in this scale); four glued copies are neither of them (`four_not_constrA`, next section).

**The plaquettes.** What the tree has: on the 4D lattice the six faces of a cube carry one flux and four cubes meet at
a face (`RH.CubeGlue.cube_flux`, `four_cubes`); the flux patterns are a code generated by the cubes and six planes
(`RH.LatticeCode.faceCode_eq`); and the tetracode glues four copies of the colour lattice `A₂` into `E8`
(`e8_glue`, `Vendor/Whole/Dec23/CubeGlue/Tetracode.lean`). So "four copies glued" is already in the tree one level down:
four `A₂` make `E8`; here four `E8` make rank 32. The two gluings use different codes (the tetracode over `ℤ/3`; here the
parity and repetition codes over `ℤ/2`). The tie to the plaquettes is the next section. A count, measured in
`copies.out` and not a theorem: one cube of the 4D lattice has 16 sites, 32 links, 24 plaquettes and 8 cubes, which is
`8 × (2, 4, 3, 1)`. What is proved in the next section puts a plane on each of the 16 sites (`16 × 2 = 32`), not a
coordinate on each of the 32 links.

## Four copies are a plaquette of plaquettes (`FourCorners.lean`)

Tom: "and 4 is 32 is this the higher fractcal of the plaquesst"; then "dude you are retarded", "you're fable on extra I
have to handhold you every step of the way", after the first answer listed what was not established and asked whether
to prove it.

In plain terms: yes. Put one copy of a lattice on each of the four corners of a plaquette and ask two things: any two
corners differ by a vector of the doubled copy, and the four corners add up to twice a vector. With the plane `ℤ²` on the
corners the rule gives `E8`. With `E8` on the corners the same rule gives the rank-32 lattice of four glued copies. The
twist that three copies need drops out at four. The last condition, an even corner sum, is the parity rule of four
`SU(2)` fluxes meeting at a face of the 4D lattice.

- **The step.** `four L M`: families `(u₀, u₁, u₂, u₃)` in `L` with `uᵢ − uⱼ ∈ M` and `Σ uᵢ ∈ 2L`. `four_iff_doubled`: it is
  two doublings, `(e, e + v, e + a, e + v + a + b)` with `e ∈ L`, `v, a ∈ M`, `b ∈ 2L`. `four_min`: if `L` has minimum
  `m` and `M` minimum `2m`, `four L M` has minimum `4m`. `Rung`, `Rung.next`, `Rung.iter_min`: the pair
  `(four L M, four M 2L)` satisfies the hypotheses again with `4m`, so the step repeats; the rank is multiplied by 4 and
  the minimum in the unimodular scale by 2 at each step.
- **`E8` is the step over the plane.** `cA_plane`: the tree's `E8` (`RH.OpenAIERH.Tensor.cA`) is `four ℤ² M₂` on the bit-0
  pairs `{2k, 2k + 1}`, `M₂` the vectors of even coordinate sum (the plane under the `2 × 2` Hadamard matrix).
  `latA_plane`: the tree's `A = had(E8)` is `four M₂ 2ℤ²`, the doubling of that level. `mem_latA_iff`: `A` is the vectors
  with all eight coordinates of one parity and sum divisible by 4. `e8_cube_faces`: `E8` is the integer fields on the
  cube `2³` whose six faces have even corner sums.
- **Four copies of `E8` are the step over `E8`.** `gluedN_four`: for a twist whose copy of `A` spans `E8` with `A`,
  `gluedN 4 K = four E8 A`; the right side has no twist in it. The spanning is a certificate `P · KA + Q · K = 1`
  (`decF`, `decB`, `dec_of_cert`). `twist_drops_out`: the fivefold turn and the tree's twist give the same lattice.
- **The plaquette rule on the cell `2² × 2³`.** `four_plaquettes`: each block is in `E8`; two blocks at two points have an
  even sum; the four blocks at one point have an even sum.
- **Rank 32, even, determinant `±1`, no roots.** `four_e8_lattice`: an additive isomorphism from `ℤ³²` (as
  `Fin 4 → Fin 8 → ℤ`) with `Σ uᵢ · uᵢ' = 4 Σ cⱼ · G4 j k · c'ₖ`; the assembled Gram matrix `G32` has an integral inverse;
  the form is even; no nonzero vector has norm below 4. The Gram blocks are `[[2E, KE, KE, E], [KE, 2E, E, KE],
  [KE, E, 2E, KE], [E, KE, KE, 2E]]`, `E` the Cartan matrix, `K = KA`, `K² = 2`: over `ℤ[K]` this is `M ⊗ M` times
  `E`, `M = [[K, 1], [1, K]]`, `det M = 1` (the inverse blocks are `M⁻¹ ⊗ M⁻¹` after `E⁻¹`).
- **Not Construction A.** `four_not_constrA`: no isometry from Construction A of any binary code of length 32, in
  particular neither lattice of the tree's `rank32_lattices_not_isometric`.
- **The tower.** `levels`: `e8Rung` is `planeRung.next` in the coordinates `pairs`, and `gluedN 4 K` is `e8Rung.next`.
  `e8_tower_min`: after `n` steps over `E8`, rank `8 · 4ⁿ`, every nonzero vector has sum of dot squares at least `4ⁿ⁺¹`.
- **The four cubes at a face.** `four_flux_even`: `∫ χ_{a₀} χ_{a₁} χ_{a₂} χ_{a₃}` over `SU(2)` vanishes unless
  `a₀ + a₁ + a₂ + a₃` is even (the centre `−1`); this is the group integral of `RH.CubeGlue.four_cubes` with nothing on
  the shared face. `flux_word_iff`: for `e ∈ A` outside `2E8`, `(aᵢ e)` is in `four E8 A` exactly when `Σ aᵢ` is even.
  `four_cubes_glue`: fluxes of four cubes that do not integrate to zero give a vector `(aᵢ e)` of the four-copy lattice
  for every `e ∈ A`.
- `plaquette_of_plaquettes` states these together (seven statements).

Quick test `scratch/four_fold.py`, `four_fold.out` (not a receipt; the tree's matrices, exact integers, all checks
pass): the statements above as equalities of lattices by Hermite normal form; also the reduction mod 2 is the affine
functions on the cell `2⁵`, `four(E8, A) = RM(1, 5) + 2 RM(3, 5) + 4ℤ³²` on the monomial lifts, and level three (rank 128,
form `⅛ u · u'`) has determinant 1 and is even. `scratch/gen_four.py`, `gen_four.out`: the certificates and the block
identities the Lean checks.

Cited, not in Lean: two doublings `(e, e + v, e + a, e + v + a + b)` over `ℤ[i] ⊃ (1 + i) ⊃ 2` is the squaring
construction of the Barnes–Wall lattices (Forney; Conway–Sloane), and `RM(1, 5) + 2 RM(3, 5) + 4ℤ³²` is their
Construction D form, so the four-copy lattice would be the Barnes–Wall lattice of rank 32. The tree has no second
definition of that lattice to compare with (`Vendor/Nov02/CascadeBridge.lean` names it at `d = 32` in a table).

## The path theorem

`RH.InversionPath.inversion_path` (`Path.lean`) is one conjunction of 44 statements, each the type of a theorem of the
tree (`type_of%`), in the order of the path: `turok_hecke` over `ℝ`; J2; `turok_rung` (the rung `D` is Turok's universe
`(λ, κ, r) = (1, D/3, D − 1)` with turning points `1` and `D − 1`); J3 and its two instances; J1; J4; J5;
`walsh_walsh_frob`; `frob_inversion_doubles`; `RH.CodeDescent.units_tower`, `latDet_eq_one_iff`;
`RH.Turyn.golay_from_tensor`, `leech_from_three_E8`; J6 with the point count and Hasse; then
`frey_is_sheet_quotient`, `abc_triple_step_167`, `frey_hole_inversion`, `abc_height_inv`,
`RH.FreyStitch.abc_iff_freySzpiro`, `freySzpiro`, `RH.BealBridge.beal_on_shtuka`, `cold_kerr_fixed_point`,
`RH.QueensKerr.triple_solution_iff`, `prime_touch_inversion`,
`RH.PhaseIndependence.prime_touches_real_of_piPrimeLogs`, `frey_angles_linearIndependent`,
`frey_angles_of_logIndependence`, `RH.PhaseIndependence.phi_rpow_e_of_schanuel`, `sheet_swap_ss_iff`,
`frey_ss_iff_time_torus`, `ss_cells_are_frey`, `turokX_root_of_unity`, `degree25_golden` (itself ten statements), `nodes_compared` (seven), `fractal_tower` (nine), `gluings_compared` (six), `gluedN_min`, `four_copies_fivefold`, `plaquette_of_plaquettes` (seven). Three of the conjuncts are implications
from OpenAI's statements (`OAIPiPrimeLogs`, `OAILogIndependence`, `OAISchanuel`); the theorem assumes none of them.

It is a conjunction: it places the statements on shared objects (one hole, one code, one modulus, one inversion) and
does not derive one from the next. The joins themselves are the theorems that compose two modules.

## The overview page

`scripts/overviewview.py`, `dag/viewer/overview.html`: a fourth hub, the inversion `u ↦ u⁻¹`, with nine links (the
billiard, the holes, the codes, the Brandt graphs, the Hecke quadratic, the rapidity, the arithmetic box, ζ through the
degree-25 local factor, and the arithmetic box to the rapidity). `RH.PhaseIndependence` is now in the rapidity's area. Statements built after the last
regeneration of `dag/graph.jsonl` are listed in `SINCE_GRAPH` and checked in their module's source; the page marks them
"built after the statement graph". 31 links on 133 statements. `dag/viewer/index.html` and the statement graph carry the
new theorems at the next regeneration of `dag/graph.jsonl`.

## Not done

- J7 (Hasse for the twist at every `n` from `WeilConjectures.hasse_elliptic_curve`), J8 (the theta map as functions),
  J9 (the rootless rank-24 lattice as the tree's Leech lattice), J10 (the code tensor inside OpenAI's comparison), J11 (a
  model of Turok's field on the fifteen cells).
- The multiplicity of the step at a general level: `sheet_swap_ss_iff` says the quotient is a cell, `sheet_swap_brandt_step`
  at 167 also gives the entry of the Brandt matrix. The FLT tree's `ssJSet` is over an algebraically closed field, so the
  cells over `𝔽_{q²}` and the Frobenius swap on them are not in this statement.
- For an integer triple, `q ∣ deuring` (`RH.FreyStitch.freyAB_hasse_eq_zero_iff`, over `𝔽_q`) joined to
  `(freyAB A B).j ∈ ssJSet q K` over the closure: it needs the Hasse invariant under base change.
- The other four of the six anharmonic substitutions of the modulus, and the triple `3 + 125 = 128` at 167.
- OpenAI's Schanuel as a theorem of the tree: it would turn `frey_angles_of_logIndependence`, `prime_touches_*` and
  `phi_rpow_e_of_schanuel` from doors into statements with no hypothesis.
- `RH.BealBridge.beal_on_shtuka` and `triple_solution_iff` are in the path theorem as they stand; no new statement about
  Beal on the modulus was needed or written.
- Four corners: `gluedN_four` for every Turyn twist from `IsTurynTwist` alone (the spanning `A + K(A) = E8` is proved by
  certificate for the two twists, not from `A ∩ K(A) = 2E8`); the determinant at the levels above rank 32 (level three is
  in the quick test only); a definition of the Barnes–Wall lattice in the tree to compare with; five copies; the
  tetracode gluing of four `A₂` and this gluing of four planes as two readings of one `E8` beyond both being proved
  on the tree's `E8`.
