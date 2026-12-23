# Tom's thermodynamic material, read against the record, and the half wired to it (2026-12-22)

Tom: "how are dimensions working I say 8d, or d-1/2 … holographic projection as well as wiring to the frobenius", "I have
very good thermodynamic materials as well", "Read the notes", "join the half to the zero-temperature rung", "build join wire
it all together".

## How this was read

Four readers (Opus), read-only, each file read in full unless listed below. Every Lean name was checked against the built
tree (`Vendor/`, `Definitions/`, `Theorems/`, `Solutions/`) by grep.

1. `intake/raw/thesis_rh/`: `RICCI_THERMO_THETA_CONNECTION_2026-09-12.md`, `PRESSURE_SOURCE_STEP_BACK_2026-09-12.md`,
   `GOLDEN_LIFT_LEAN_BRICKS_2026-09-12.md`, `lean_rh_final/RHClose/ENTROPY-ROUTE-2026-09-06.md`,
   `KERR-VACUUM-BRIDGE-2026-09-06.md`, `verification/September06Chapter4.bloch-addendum.md`: 1545 lines, all read.
2. `intake/raw/thesis_other/`: `04_substrate/AXIAL_INVOLUTION_CLOCK_2026-09-12.md`,
   `CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW_2026-09-06.md`, `CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP_2026-09-06.md`,
   `experiments/sage/ch04_substrate/238_ricci_lagrangian_synthesis.md`, `236g_munch_W_entropy_receipt.md`, and in
   `notes/Turok Correspondance/1_their_work/` the reads of Boyle–Turok 2210.01142, 2201.07279, 2109.06204: 1583 lines, all read.
3. The thesis Lean on thermodynamics (`intake/raw/thesis_lean_framework/`, `intake/raw/thesis_rh/`, 66 files by grep).
4. `thesis_other/04_substrate/chapter.md` (every section with a thermodynamic term, from its heading to the next),
   `thesis_rh/RH_PROOF_PATH_2026-09-11.md` (lines 12–460, 1115–1586, 3764–3827), `CONNECT_CH04/06/07_OPUS_2026-09-06.md` (in full).

Not read: the external references in `thesis_other/Refs/` (Perelman, CKMRV, black-hole qubit, Heisenberg notes: not Tom's);
in chapter 4, the sections without a thermodynamic term (§4.1.3, §4.1.4c after line 818, §4.4.2, §4.5.3 among them); in
RH_PROOF_PATH, lines 461–1114, 1587–3763, 3828–4051; in the thesis Lean, the files listed at the end of reader 3's list
(`YangMillsAtLevel167`, `SchurClosure`, the `RHClose/verification/*` copies, the Wick/Lee–Yang door files).

## What the material is, in one place

**Entropy and the second law.** The notes' central object is the weighted log barrier `R(f) = −Σ πᵢ log fᵢ` on the Brandt
graph `B₂(167)`, `π = 6/(83 wᵢ)`, `Z = Σ 1/wᵢ = 83/6`, with `dR/dt = −½ Σ πᵢBᵢⱼ (fᵢ − fⱼ)²/(fᵢ fⱼ) ≤ 0` (ENTROPY-ROUTE
l.72–78, RICCI_THERMO l.22–28, ch4 l.8446–8458). Built for every reversible walk: `YangMills.Walk.hasDerivAt_R`,
`sum_rate_eq_dissipation`, `R_step_le`, `loss_log_le_dissipation` (`Vendor/Nov17/WalkEntropy.lean`); `pi167` and detailed
balance (`RH.Exchange167`). Complete in thesis Lean but not built: the raw-rate form (`GraphRelativeEntropy`), time-dependent
symmetric rates (`EvolvingBrandtEntropy`), the explicit violation by the squared flow `−(3I − B)²`, rate `+1453383/41500`
(`BrandtSquaredFlowObstruction`), conductances as quaternion shells (`HomShellArithmetic167`).

**Ricci flow and Perelman.** Built: `RH.Thesis.RicciFlow.flowStep`, `flowStep_contracts`, `spectral_gap_pos`
(`(q + 1) − 2√q > 0`), `RicciClip.flowIter_energy_antitone`. Not built and not proved: Münch's `W = tI + N` monotonicity and
Perelman's, which exist only as `axiom … : True` in `Framework/YangMills/ContinuumLimit.lean`; the chain
"Deligne ⇒ gap ⇒ Li–Yau ⇒ W-monotonicity" is withdrawn by the thesis itself (ch4 l.10101, `236g` l.133). The docstring of the
built `RH.Thesis.RicciFlow` still cites that chain.

**Hartnoll's gas and the chemical potential.** `Z_q = 1/(1 − 2r cos θ + r²)`, `r = q^{−β}`, `μ = iθ/β`, `s = β + ½`
(CHEMICAL_POTENTIAL_FRAMEWORK l.38–43). Built: `RH.FabricEntropy.gas_hasSum`, `gas_matter`, `gas_photon`,
`RH.PrimonAverage.primonAverage_eq`. The ½ of `s = β + ½` is the convergence edge `|r| < 1/√q` (wired below).

**Black holes.** Kerr/CFT of the 8-dimensional cell (Lu–Mei–Pope, ch4 l.2128–2131: `S = 2πJᵢ r₀/a`, `2πTᵢ = n_s a/r₀`,
`(r₀/a)² = 1/(d − 3)`); 4D Kerr `T_H = (r₊ − r₋)/(4π(r₊² + a²))` → 0 at extremality (ch4 l.4499); the Myers–Perry half
`Σ r₊²/(r₊² + aᵢ²) = ½` at a double root (KERR-VACUUM-BRIDGE l.28–55). Built: `RH.HawkingRungs` (`kap`, `omg`, `kap_eq_kp`,
`kap_cold`, `kap_le`, `first_law_high`), `RH.KerrCFT.photon_temps`, `frobenius_of_temps`, `RH.FabricEntropy.cardy_eq_area`,
`RH.RungHoles.mp8_extremal`. Not built: any 8D surface gravity or 8D Kerr/CFT; Hollands–Wald canonical energy.

**The leftover axis.** `N = ⌊(d − 1)/2⌋` rotation planes and `(d − 1) − 2N` = one unrotated direction for even `d`
(ch4 l.163–165, 754–757; d = 8: three planes and one line). Built: `RH.RungHoles.rung_planes` (0, 0, 1, 3 on D = 1, 2, 4, 8),
`RH.SpinHalf.spinAxis_half` (`(k − 1)/2 = (k − 2)/2 + ½`), `always_half`. The thesis's `ExtremalityHalf` counts with a floor
and drops the ½; the built spin axis keeps it.

**Turok.** ESU `r_s = 9κ²/4λ`, `S_g = 0` there, `T_g = i/Δt`, `T_dS = H/2π`, the arrow of time from the Dirichlet condition at
the bang and none at the de Sitter end (2109.06204 l.49–51). Built: `RH.HartnollTurok.einstein_static_bottom`, `cay_norm_iff`,
`odd_inversion`, `RH.SheetSwap.turning_kerr`, `einstein_static_iff`, `close_to_flat_iff`. Not built: `S_g = 0`, `T_dS`, `T_g`.

**Time.** The involutions alone pick no arrow (AXIAL_INVOLUTION_CLOCK l.72–73; ch4 l.3226, 8866–8881). The built direction-
picking statement is analytic, Hawking's continuation `RH.HawkingRungs.hawking_continuation` and `zero_clock_continued`
(`|(−u)^ρ| = √u e^{−π Im ρ}` on `Re ρ = ½`).

**Holography.** No bulk/boundary formula appears in the notes or in any Lean (grep `holograph` over every `.lean`: none).
Hartnoll–Zhiboedov's dictionary is read in `READING_VEILED.md`, not built.

## Claims that do not hold as written

- `238_ricci_lagrangian_synthesis.md` l.11, 424: "the flow produces the cuboctahedron". Its own data (238f, l.505–508) give
  16 edges and degrees `[3⁸, 2⁴]`; the cuboctahedron is 4-regular with 24 edges.
- `236g_munch_W_entropy_receipt.md` l.63 states `N_∞ = −log 15 = −2.708`, but its table (l.57) has `N(50) = −1.8004`; and l.74
  ("the arrow of time is the direction of W-decrease") is contradicted by the later clock note and rests on the unproved Li–Yau
  step (l.133).
- The thesis Bekenstein files (`Framework/Riemann/BekensteinEntropy.lean`, `Framework/Alpha/BekensteinAtVacuum.lean`) prove
  integer facts and `4 = 4`; `S = A/4` is built as `RH.FabricEntropy.cardy_eq_area`.
- The "pressure" files and notes are a Moore–Penrose solve with spectral floor `κ`, not thermodynamic pressure or surface gravity.
- Several thesis Lean files close goals `by sage` (LeanSage, source not in the repository) or `native_decide` (banned in the
  built tree).

## Built today: the half wired to the thermodynamics

`Vendor/Whole/Dec22/HartnollAdelic/HalfColdRung.lean` and `ThermoHalf.lean`, namespace `RH.HawkingRungs`, 15 theorems,
standard axioms.

| Theorem | Statement |
|---|---|
| `rung_horizons_spinAxis` | rung `D ≥ 2`: `r₊ = spinAxis D = (D − 1)/2`, `r₋ = spinAxis 2 = ½` |
| `half_cold_rung_iff` | for `D ≥ 2`: `κ(D) = 0` ⇔ `r₊ = r₋` ⇔ `spinAxis D = ½` ⇔ `D = 2` |
| `swap_eq_time_iff_horizon` | the Frobenius swap `s ↦ (D − 1) − s` is time reversal `s ↦ s̄` exactly on `Re s = r₊` |
| `half_is_cold_rung` | at `D = 2`: `κ = 0`, both horizons `½`, `1 − s = s̄` ⇔ `Re s = ½`; `½` is the inner horizon of every rung |
| `kap_eq_omg_mul_sinh`, `kap_eq_omg_mul_tR`, `omg_mul_cosh` | `κ(D) = Ω(D) sinh(½ log(D − 1))`, i.e. `κ/2π = Ω T_R`; `Ω cosh = 1/(D − 1)` |
| `sinh_rapidity_eq_zero_iff` | the right temperature vanishes exactly at `D = 2` |
| `twoPi_tL_rpow` | the hole of `λ = q^s + q^{1−s}` has `2πT_L = cosh((s − ½) log q)`, least (`= 1`) exactly at `s = ½`: Hartnoll–Yang's `β = s − ½` is the left temperature's rapidity |
| `mp_ratio`, `mp_half_iff` | the Myers–Perry ratio `r₊²/(r₊² + a²)` of rung `D` is `(D − 1)/D`, `= ½` exactly at `D = 2` |
| `norm_cpow_neg_lt_iff`, `gas_half_line` | `‖q^{−s}‖ < 1/√q` ⇔ `Re s > ½`, so every matter gas `2√q cos θ` converges at `q^{−s}` on `Re s > ½` |
| `turok_cold_iff` | Turok's universe with horizons (`4λr ≤ (3κ)²`) has zero surface gravity exactly at the Einstein static universe |
| `cold_rung_wired` | the cold-rung conditions (`κ = 0`, `T_R = 0`, `r₊ = r₋`, Myers–Perry `½`, spin axis `½`) are each `D = 2`; there the swap is time reversal on `Re s = ½`; every matter gas converges exactly where `‖q^{−s}‖ < 1/√q`, `Re s > ½` |

So in Tom's terms: `8d → (8 − 1)/2 = 3.5` is three rotation planes plus the half; the half is the inner horizon `½` of every
rung, the whole of the cold rung `D = 2` (zero Hawking temperature, zero right temperature, Myers–Perry ratio `½`; Turok's
static universe is the same extremal, zero-temperature hole up to scale), the rapidity zero of the left temperature, the edge of Hartnoll's gas, and the line where the Frobenius pair
is time reversal.

## Not joined, and why

- The 8D cell's thermodynamics (`Tᵢ = 3√5/2π`, `S = 2πJᵢ/√5`, `cᵢ = 4Jᵢ/5`): no 8D surface gravity or Kerr/CFT in Lean.
- The [111] Bloch state and the golden state: with `cos θ = 1/√(D − 1)`, `tan²(θ/2) = HawkingPage.yRung D`, so [111] is `D = 4`
  (the Hagedorn point, `yRung_four`) and the golden state `D = 6`. Exact numbers, but the notes themselves say nothing selects
  [111]; not built.
- The second law (`YangMills.Walk`) and the cold rung: no statement ties the entropy rate to a rung temperature.
- Hollands–Wald: joins only through the first law `first_law_high`; the canonical energy needs `κ > 0`, i.e. `D > 2`.
- Turok's `S_g = 0`, `T_dS = H/2π`, `T_g`; Turok's arrow (only the Dirichlet half is built, `odd_inversion`).
- Holography.

## Candidates to move into the tree (complete in thesis Lean, not built)

`GraphRelativeEntropy`, `EvolvingBrandtEntropy`, `BrandtSquaredFlowObstruction`, `HomShellArithmetic167`, the raw-rate
instance of `BrandtGraphEntropy`, `KappaNoncollapsing`, `GoldenLadder`, `ExtremalityHalf`, `DeBruijnBudget.budgetPolynomial_admissible`.
