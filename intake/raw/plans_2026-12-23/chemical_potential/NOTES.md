# Chemical potential and charge, wired onto Hartnoll's gas (2026-12-23)

Tom: "We did some work with chemical potentials that was really promising before moving on. Can you look at that and make sure
that we're not missed anything here? Wire together, charge as well.", "should be recent", "we link up with some of the Hartnell
work"; then "Prove one flow step minimises cost plus relative entropy; no pair production", "don't we have ricci heat flow",
"we have more broad ones", "We did this after November 20th … We had chemical potentials and charges and heat flow", "Join the Ricci step
and today's gas to the Hawking work, then file it".

Lean in the tree: `Vendor.Whole.Dec23.ChemicalPotential.{ChargedGas, ColourCharge, HartnollLevel, FluxColour,
RicciStep, HawkingPotential}`, namespace
`RH.ChemicalPotential`, 127 theorems, standard axioms (`Axioms.lean`, `axioms.out`). Peak about 7 GB each, 7–10 s to build.

## Where the chemical potential was

| Place | What it had | What it was not joined to |
|---|---|---|
| **`RH.HawkingRungs`** (Nov 22, `plans_2026-11-22/hecke_touch/NOTES.md` l.1098–1252) | the horizon's rotation `Ω` as the chemical potential of the charge `m` in Hawking's factor, on every rung; the compressed limit; `φ⁻²` per unit charge below the rest rung | the gas, OpenAI's functions, a variational principle. Missed on the first pass here |
| `RH.RicciHorth` (Nov 16), `RH.Thesis.RicciFlow`, `RicciClip` (Nov 1) | the heat flow at every cascade level and on every finite weighted graph, with convergence; the curvature step `w ↦ (1 − hκ) w` on one edge, `κ` a free number | the entropy; a curvature of the graph |
| `RH.TensorPhysics` (Dec 14) | an OpenAI tag is a chemical potential on their Bose potential (`local_le_shifted`, `saving_bounds`) | the charge; Hartnoll's gas |
| `RH.FabricEntropy` §3, `RH.PrimonAverage` (Dec 14) | the one-prime charged gas, its convergence, its Plancherel average | the potential as a variable; the charge sectors; OpenAI's functions |
| `RH.BilliardBound` `HYLevel` (Dec 23) | Hartnoll–Yang's `ℓ = 0` sector at every level: the photon wins | the potential and the charge |
| `RH.HawkingRungs` `ThermoHalf` (Dec 22), `RH.KerrCFT` | the ½ as the edge of the gas; the hole's temperatures | the potential |
| `RH.Bootstrap.Kerr` (Nov 16) | the Poisson kernel of a Kerr hole in `κ₊`, `Ω₊` | the gas |
| `RH.HeckeLeeYang` (Dec 14) | the zeros of every Hecke Ising model on the unit circle of the fugacity | the potential |
| `YangMills.Walk` (Nov 17) | the entropy's dissipation on a reversible walk | the potential `−1/f` (`CHEMICAL-POTENTIAL-ROUTE-2026-09-06.md`: "not yet been formalized") |
| `RH.ColourGlue` (Dec 23) | the colour charge modulo `N` (`neutral`) | the gas's charge |
| `RH.FluxQuantumNumbers` (Dec 21–22) | the `ℤ₃` charge of the vacuum's fluxes | the colour charge |
| the September notes (`thesis_other/CHEMICAL_*`, `LEPTON_BANACH_CHEMICAL_RICCI`) | the depth equation as a stationarity; its sum as an occupation | anything in Lean |

## What is proved

With `λ = 2√q cosh m`, the Frobenius pair is `√q e^{±m}`. There are two potentials (over the temperature): `½ log q` for the number of
quanta, common to both species, which lowers the energy `s log q` to `(s − ½) log q`, and `m` for the charge. "The potential is imaginary"
is said of `m` only: each species' potential is `½ log q ± iθ` (`CHECK_CHEMICAL_HEIGHTS` B1 corrects the shorter sentence in the thesis).

1. **One object.** The charged pair is two of OpenAI's Bose modes, at `ε − μ` and `ε + μ` (`pair_hasSum`); it converges exactly for
   `|μ| < ε` (`pair_summable_iff`). Its mean charge is a difference of their occupations and responds with their density
   (`hasDerivAt_grand`, `hasDerivAt_meanCharge`).
2. **Real and imaginary.** Ramanujan's bound says that the charge's potential `m` is imaginary (`ramanujan_iff_imaginary`); above it `m` is real and is the
   rapidity of the hole's left and right temperatures (`real_iff_photonic`, `potential_temps`). A pole of the gas is off `Re s = ½` by
   `|Re m|/log q` (`pole_re`): on the line for an imaginary potential, at `0` or `1` for the photon's `½ log q` (`pole_line`).
3. **The photon condenses at `s = 1`, at every prime at once** (`photon_condenses`).
4. **Charge.** The sector of charge `Q` is `r^{|Q|}/(1 − r²)` (`sector_hasSum`), at every fugacity (`charge_expansion`). The angle of a
   Hecke state is the variable of the charge's characteristic function (`charge_law`), and that function is the Kerr hole's kernel
   `κ₊/(1/(2r₊) − Ω₊ cos θ)` up to the constant (`kerr_charge`). At rung `p + 1` the gas is neutral with probability `yRung (p + 1)`, the
   rung's Boltzmann variable (`neutral_rung`): `2 − √3` at `D = 4`.
5. **Hartnoll–Yang at every level** (`level_pressure`): the free energy density is the pressure of the photon's pairs, at real potentials
   `½ log p`; the states at imaginary potentials lose; each of the photon's pairs has positive mean charge.
6. **The average over imaginary potentials** is `−(q − 1)/2` neutral Bose modes of energy `2s log q` (`average_neutral`).
7. **Colour.** A step `2π/N` of the imaginary potential of the quark number is an element of the centre of `SU(N)` and is absorbed by the
   colour average (`colour_twist`, `quarkGas_period`). `a` quarks and `b` antiquarks carry Hartnoll's charge `a − b` and are neutral only if
   `N ∣ a − b` (`word_charge`, `neutral_charge`): meson, no diquark, baryon at the charges `0, 2, 3` (`hadrons`). Averaging Hartnoll's gas
   over the centre keeps the charges divisible by `N` (`centre_projection`).
8. **Electric charge.** With `2/3` and `−1/3`, a full electric turn is the centre element `(e^{2πi/3})²` on both quarks (`electric_turn`), so
   the colour average has the period `2π` (`electric_period`) and neutral combinations have integral charge (`electric_integral`).
9. **The vacuum's fluxes.** Their `ℤ₃` charge is the triality of a colour, and the corner swap (Frobenius on the residue) is colour
   conjugation (`flux_triality`, `swap_conj`); three fluxes of the vacuum's sector are a baryon, its four together are not neutral
   (`vacuum_three`, `vacuum_four`).
10. **Tags, zeros, entropy, depth.** Tags raise the energy of both charges (`tagged_pair`); zeros of Hecke Ising models are at imaginary
    potentials (`ising_zero_imaginary`); the entropy of a reversible walk is dissipated by differences of `−1/f` and stops when it is one
    along every edge (`dissipation_eq`, `equilibrium_iff`, `second_law`); a mode of potential `m` is multiplied by `cosh m/cosh η` in one step
    (`walk_mode`); the depth equation is a stationarity whose correction is a sum of Bose occupations (`depth_stationary`,
    `occupation_eq_tail`).
11. **Two primes.** For a set of states, the potentials of two primes act on one another by the covariance of the two eigenvalues,
    `Tr(T_qT_r)/h − Tr T_q Tr T_r/h²` in terms of the states' eigenvalues (`joint_response`); zero for one state. This is the response of
    `CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW` §3 and `CHEMICAL_POTENTIAL_SAGE_TESTS` §1 at zero fugacity.
12. **One Ricci step minimises cost plus relative entropy** (`RicciStep`). The normalised step of the record's `flowStep` from a law `p` is the
    only minimiser of `Σ C_e x_e + (1/h) Σ x_e log (x_e/p_e)` over the laws on the edges of `p`, `C_e = −(1/h) log (1 − hκ_e)`
    (`lawStep_unique_min`); the cost is at least the curvature and tends to it as `h → 0` (`curvature_le_stepCost`, `tendsto_stepCost`); the
    step is the one positive law at which every edge has the same chemical potential (`equilibrium_step_iff`), and it fixes a law exactly when
    the curvature is one number on its edges (`lawStep_fixed_iff`). With Ollivier's curvature for any distance (`ollivier`) it is a step on
    every reversible walk (`ricciWalk`, `ricciWalk_row_min`, `ricciWalk_edge_min`), at every step of the flow (`ricciFlow_min`) and on every
    half-step family (`family_ricci_min`).
13. **The heat flow, beside it.** The record's heat step minimises the same kind of action with the square of the distance:
    `RicciHorth.dStep` on every finite weighted graph (`graph_heat_min`), `RicciHorth.flowStep` at every cascade level, by the Hodge index
    (`level_heat_min`, `hecke_heat_min`), and `RicciClip.flowMap` (`clip_heat_min`). After a curvature step the heat flow goes to the new
    photon, given a gap (`stepped_heat_tendsto`).
14. **The Hawking work** (`HawkingPotential`). At the rung's temperature `κ(D)/2π` the pair of energy `ω` and potential `mΩ(D)` has Hawking's
    numbers (`hawking_number`, `hawking_charge`) and converges exactly when `|m|Ω < ω`, below superradiance (`superradiance_threshold`). At
    the rest rung the modes with `m < ω` empty, the superradiant ones stay (`cold_dichotomy`), and the mode `ω = m` keeps `1/(e^{4πm} − 1)`
    (`bps_number`); below it there is a rung where the mode `ω = m = 1` has the number `1/φ` (`golden_number`). `Ω/κ = 1/sinh η`, `η` the
    photon's potential in Hartnoll's gas at `D − 1` (`potential_over_temperature`, `kap_tanh`), whose charge is read off `κ(D)` and `Ω(D)`
    (`rung_charge`).
15. **Hawking's emission is a Ricci step.** Every Boltzmann law is one, with step `1/T` (`boltz_eq_lawStep`), and every Ricci step is a
    Boltzmann law at the temperature `1/h` (`lawStep_eq_boltz`, `ricciWalk_row_boltz`). So Hawking's law on finitely many modes is the only
    minimiser of `⟨ω⟩ − Ω⟨m⟩ − Φ⟨c⟩ + T·(relative entropy)` (`hawking_unique_min`, `hawking_eq_ricci`), and in that step a mode has negative
    curvature exactly when it is superradiant (`superradiant_curvature`).

## Put in, not derived

- The electric charges `2/3` and `−1/3`.
- The colour given to a flux by its `ℤ₃` charge (`fluxColour`): a definition.
- In `depth_stationary`: the backbone `b`, the coefficient `c` and the digits `δ` of the lepton equation; the statement holds for any.
- The electric potential `Φ` of `hawking_unique_min`: a free number; the rungs carry no electric charge.
- The curvatures of `hawking_eq_ricci`: those that make the law a step. That they are Ollivier's curvatures of a graph is not claimed.
- The gap of the stepped walk in `stepped_heat_tendsto`: a hypothesis.
- `level_pressure` takes Ramanujan's bound for the states other than the photon as a hypothesis, as `hy_level_photon` does.

## In the notes and still not in Lean

- The values of the two-prime response at level 167 (`274/225` for `2, 7`, `282/225` for `3, 5`), and the response away from zero
  fugacity.
- The sources on the graph at level 167 (`CHEMICAL_POTENTIAL_SAGE_TESTS` §3–5): the golden pair does not see the cells `0, 11, 12`; the edge
  `(7, 8)` moves only the golden pair; eight edges mix it with the rest.
- The entropy balance when the stationary measure moves with the flow (`CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP` §7). In `RicciStep` the cost and
  the reference law change at every step, and no one function is shown to decrease along the flow.
- Ollivier's curvatures of a given level as numbers (at 167: `−2/3, −1/3, 0, 1/3`, computed in Sage).
- The gradient test there: Ricci's flow is not the gradient flow of the gas's free energy (§5, §6), computed in Sage only.
- Pair production from a changing frequency (`CHEMICAL_RICCI_OCCUPATION_MECHANISM` §4): left out on Tom's word.
- The electric charge of the level-197 curve (`THE_PICTURE` l.454) against the charge here.

## What was read

In full: `CHEMICAL-POTENTIAL-ROUTE`, `CHEMICAL_POTENTIAL_FRAMEWORK_REVIEW`, `CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP`,
`CHEMICAL_POTENTIAL_SAGE_TESTS`, `CHEMICAL_RICCI_OCCUPATION_MECHANISM`, `CHEMICAL_DETERMINANT_ACTION`, `LEPTON_BANACH_CHEMICAL_RICCI`,
`CHECK_CHEMICAL_HEIGHTS` (all 2026-09-06), `READING_THERMO.md`, `hecke_touch/NOTES.md` l.1085–1275, and the Lean of the modules in the table that the joins use. In part:
`DERIVATION_FROM_HARTNOLL_PRIMON` (§A.3–A.4 and the lines with "charge" or "chemical"), `E8_CM_BPS_HARTNOLL_BRIDGE`, `THE_PICTURE` and
`CONNECT_CH04–CH11` (those lines only).
