# inversion_path: one inversion, from Turok's sheet swap to the codes and to abc, Beal and Schanuel

Tom, 2026-12-24: "Write joins and hub / J1 to J6, the path theorem, then the inversion hub on the overview page". Then,
on seeing the hub: "why isn;t beal, and abc schenel intergrated into any of this we did a ton of work on that", "please
don't tell me its in temp and have been lost".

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
| `Path.lean` | 2 | `turok_rung`, `inversion_path` |

Each built with `lake build Vendor.Whole.Dec24.InversionPath.<File>` under the memory guard
(`intake/raw/plans_2026-12-23/alpoge_zeros_port/tools/sysguard.sh`, lowest available memory 10.9 GB). `Axioms.lean` here
prints 43 of the 61 theorems (`axioms.out`): 41 on `[propext, Classical.choice, Quot.sound]`, `toF8_bijective` on
`[propext]`, `frey_swap` on `[propext, Quot.sound]`. No `sorry`, no `native_decide`; the finite checks are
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

## The path theorem

`RH.InversionPath.inversion_path` (`Path.lean`) is one conjunction of 33 statements, each the type of a theorem of the
tree (`type_of%`), in the order of the path: `turok_hecke` over `ℝ`; J2; `turok_rung` (the rung `D` is Turok's universe
`(λ, κ, r) = (1, D/3, D − 1)` with turning points `1` and `D − 1`); J3 and its two instances; J1; J4; J5;
`walsh_walsh_frob`; `frob_inversion_doubles`; `RH.CodeDescent.units_tower`, `latDet_eq_one_iff`;
`RH.Turyn.golay_from_tensor`, `leech_from_three_E8`; J6 with the point count and Hasse; then
`frey_is_sheet_quotient`, `abc_triple_step_167`, `frey_hole_inversion`, `abc_height_inv`,
`RH.FreyStitch.abc_iff_freySzpiro`, `freySzpiro`, `RH.BealBridge.beal_on_shtuka`, `cold_kerr_fixed_point`,
`RH.QueensKerr.triple_solution_iff`, `prime_touch_inversion`,
`RH.PhaseIndependence.prime_touches_real_of_piPrimeLogs`, `frey_angles_linearIndependent`,
`frey_angles_of_logIndependence`, `RH.PhaseIndependence.phi_rpow_e_of_schanuel`. Three of the conjuncts are implications
from OpenAI's statements (`OAIPiPrimeLogs`, `OAILogIndependence`, `OAISchanuel`); the theorem assumes none of them.

It is a conjunction: it places the statements on shared objects (one hole, one code, one modulus, one inversion) and
does not derive one from the next. The joins themselves are the theorems that compose two modules.

## The overview page

`scripts/overviewview.py`, `dag/viewer/overview.html`: a fourth hub, the inversion `u ↦ u⁻¹`, with eight links (the
billiard, the holes, the codes, the Brandt graphs, the Hecke quadratic, the rapidity, the arithmetic box, and the
arithmetic box to the rapidity). `RH.PhaseIndependence` is now in the rapidity's area. Statements built after the last
regeneration of `dag/graph.jsonl` are listed in `SINCE_GRAPH` and checked in their module's source; the page marks them
"built after the statement graph". 30 links on 95 statements. `dag/viewer/index.html` and the statement graph carry the
new theorems at the next regeneration of `dag/graph.jsonl`.

## Not done

- J7 (Hasse for the twist at every `n` from `WeilConjectures.hasse_elliptic_curve`), J8 (the theta map as functions),
  J9 (the rootless rank-24 lattice as the tree's Leech lattice), J10 (the code tensor inside OpenAI's comparison), J11 (a
  model of Turok's field on the fifteen cells).
- The Frey curve of a general triple as a cell at a general supersingular prime: `frey_is_sheet_quotient` is over any
  field, `sheet_swap_brandt_step` is at 167 only (the general statement needs the supersingular `j`'s of the level).
- The other four of the six anharmonic substitutions of the modulus, and the triple `3 + 125 = 128` at 167.
- OpenAI's Schanuel as a theorem of the tree: it would turn `frey_angles_of_logIndependence`, `prime_touches_*` and
  `phi_rpow_e_of_schanuel` from doors into statements with no hypothesis.
- `RH.BealBridge.beal_on_shtuka` and `triple_solution_iff` are in the path theorem as they stand; no new statement about
  Beal on the modulus was needed or written.
