#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""scripts/overviewview.py — write dag/viewer/overview.html: one map of the whole record. Every area (ζ and L-functions, gauge theory,
black holes, Brandt graphs and the shtuka, codes and lattices, the billiard and the M-theory vacuum, the holes placed, the
arithmetic of abc / Frey / BSD) is joined to four hubs: the Hecke quadratic X² − λX + q, the rapidity ½ log q, the modular
table, and the inversion u ↦ u⁻¹ (the path from the sheet swap to the codes and to the arithmetic of a + b = c). Each link is labelled by the Lean statements that make it; each statement is looked up in dag/graph.jsonl and
dag/routes.jsonl (its module, its open flag), and the generator stops if one is missing; a statement built after the last
regeneration of the graph is listed in SINCE_GRAPH with its module and is checked in that module's source instead. The counts of dependency edges between
areas are read from dag/graph.jsonl by namespace. 
The page is README.md, section by section, in its order and its words, with its map drawn here as SVG; then every page of the site
(viewer_nav.SECTIONS); then what we have, every page, the newest, where it stands and the milestones (docs/record/), the film's questions, the map of areas and its links. So the
page changes when README.md does: run this script after an edit there. Every file that README.md links to is looked up, and every Lean name beside its
link is looked up in that file, or the generator stops. An argument is where to write instead of dag/viewer/overview.html. No library. Run from the
repo root with /usr/bin/python3."""
import collections, html, json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import viewer_nav   # the one list of pages, with a line for each

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

# areas: (key, title, page, namespace prefixes)
AREAS = [
    ('zeta', 'ζ and L-functions', 'zeros.html', ['RH', 'RH.TieOut', 'RH.Thesis.Xi', 'RH.Golden', 'RH.PhotonSector', 'RH.OpenAIERH', 'RH.ProofStitch',
     'RH.AlpoClose', 'RH.KnotsPrimes', 'RH.DedekindLine', 'RH.Hub', 'RH.Stitch', 'RH.ConnectLeeYang', 'RH.Thesis.Transfer',
     'RH.Thesis.PhotonFree', 'RH.SelbergHalf', 'RH.TwinLink', 'RH.TwinPrime', 'RH.LatticeGenerator', 'RH.HeatPull', 'RH.LatticeHP', 'RH.WindowAverage']),
    ('gauge', 'Gauge theory', 'yangmills.html', ['RH.WilsonLoops', 'RH.WilsonBessel', 'RH.WilsonHecke', 'RH.WilsonEdgeODE', 'RH.WilsonTorus',
     'RH.MigdalJoin', 'RH.ClassGaugeBridge', 'RH.HeckeGauge', 'RH.HeckeAngleLaw', 'RH.YangMillsTheta', 'RH.SU3Torus', 'RH.EisensteinCount', 'YMCentre',
     'YangMills', 'YMIRBasin', 'StatementsV3', 'RH.YMDictionary', 'RH.BrandtLoops', 'RH.TensorLoops', 'RH.ThesisDirac', 'RH.MKSpectral', 'RH.PurerInputs', 'RH.SwapGrowth', 'RH.PurerDuality', 'RH.TwistBondMove', 'RH.TwistJoin', 'RH.ConfinedPeak', 'RH.MassRule', 'RH.TurnCost', 'RH.TurnHand', 'RH.TwistAction', 'RH.TwistAction2D']),
    ('holes', 'Black holes', 'physics.html', ['RH.HeckeHoles', 'RH.KerrCFT', 'RH.HorizonHecke', 'RH.HorizonFreeEnergy', 'RH.FabricEntropy',
     'RH.KerrComplexTime', 'RH.KerrOfRH', 'RH.HawkingPage', 'RH.HawkingRungs', 'RH.ModularHole', 'RH.ModularHoleZ', 'RH.LadderHoles',
     'RH.RungHoles', 'RH.GlobalHoles', 'RH.Rank24Holes', 'RH.PrimonAverage', 'RH.HotHole', 'RH.HoleDirections', 'RH.HoleStretch', 'RH.HalfBoost']),
    ('rapidity', 'The rapidity ½ log q', 'physics.html', ['RH.BoostRotation', 'RH.DoubleCopy', 'RH.LucasDiophantine', 'RH.TreeTrapping',
     'RH.GapSurvival', 'RH.TouchStep', 'RH.ExchangeCoupling', 'RH.TensorPhysics', 'RH.PhaseIndependence']),
    ('shtuka', 'Brandt graphs, shtuka', 'shtuka.html', ['RH.ShtukaFamily', 'RH.AbsoluteShtuka', 'RH.GlobalShtuka', 'RH.HurwitzShtuka',
     'RH.GaussianShtuka', 'RH.ShtukaMassLaw', 'RH.ShtukaThree', 'RH.ShtukaRungs', 'RH.ShtukaRH', 'RH.CdBalance', 'RH.GluedGenus',
     'RH.Rank16Holonomy', 'RH.Rank24Ladder', 'RH.EsTower', 'RH.BrandtTower', 'RH.HeckeTau', 'RH.MassCongruence', 'RH.HeckeLeeYang',
     'RH.VertexWalks', 'RH.EichlerRelation', 'RH.OpenEnd', 'RH.BrandtCommute', 'RH.MeasurementFrobenius', 'RH.ThesisCh9']),
    ('codes', 'Codes and lattices', 'codes.html', ['RH.CodeLadder', 'RH.CodeDescent', 'RH.Turyn', 'RH.TwistLadder', 'RH.PrimeLadder',
     'RH.LeechLattice', 'RH.CodeZeta', 'RH.E8Anisotropy', 'RH.LisiTriality', 'RH.OpenAIERH.Tensor', 'RH.E8Modular', 'RH.E8Harmonic', 'RH.GoldenLadder', 'RH.IcosianPrimes', 'RH.LeechDesigns', 'RH.EnergyLP', 'RH.FibSquares', 'RH.HermiteJoin', 'RH.ThesisCh8', 'RH.KissingSlope', 'RH.OneRule']),
    ('cosmos', 'Billiard, M-theory vacuum', 'roots.html', ['RH.BilliardBound', 'RH.HartnollTurok', 'RH.HartnollTurokVacuum',
     'RH.FriedmannBilliard', 'RH.ReferenceWell', 'RH.DeSitterWell', 'RH.WallLattice', 'RH.WallFlux', 'RH.FluxQuaternion',
     'RH.FluxQuantumNumbers', 'RH.RamifiedFrobenius', 'RH.PizerOrder', 'RH.QuaternionRung', 'RH.SheetSwap', 'RH.VacuumUniverse',
     'RH.HeckeDimension', 'RH.WaveSystem']),
    ('placed', 'The holes placed', 'torus.html', ['RH.HolePlacement', 'RH.HoleRotation']),
    ('arith', 'abc, Frey, Beal, BSD', 'graph.html#/live', ['RH.AbcRow', 'RH.AbcEffective', 'RH.AbcSubspace', 'RH.BealBridge', 'RH.FreyStitch',
     'RH.FreyCollapse', 'RH.MordellWeil', 'RH.BsdRank', 'RH.FLTRamanujan', 'RH.ERHBridge', 'RH.FourRows', 'RH.SpectralShtuka', 'RH.FiveProved', 'RH.FreyChain']),
]

# the links: (from, to, short label, plain sentence, Lean statements)
LINKS = [
    ('holes', 'quad', 'horizon = Hecke factor', 'A black hole\'s horizon equation is the Hecke quadratic of a prime: its horizons are the Frobenius roots over 2.',
     ['RH.HeckeHoles.kerrDelta_hole', 'RH.HorizonHecke.horizon_is_hecke_factor']),
    ('shtuka', 'quad', 'Frobenius at ℓ', 'On the shtuka\'s genus, Frobenius at each prime ℓ is the Hecke polynomial X² − aX + ℓ; Ramanujan\'s Δ gives a hole at every prime.',
     ['RH.ShtukaRungs.shtuka_rungs', 'RH.LadderHoles.tau_hole_iff']),
    ('codes', 'quad', 'code zeta = holes', 'The zeta functions of the Hamming and Golay codes factor into holes of degree 2.',
     ['RH.CodeZeta.hamming_hole', 'RH.CodeZeta.golay_holes']),
    ('cosmos', 'quad', 'vacuum = Hecke factor', 'The M-theory volume potential is the Hecke quadratic; the sign of the vacuum energy is the regime of the hole.',
     ['RH.DeSitterWell.pot_hecke', 'RH.DeSitterWell.vacuum_regime']),
    ('placed', 'quad', 'root √q e^δ', 'Each hole is glued by its Frobenius root √q e^δ, a root of X² − 2√q cosh δ X + q.',
     ['RH.HoleRotation.root_quadratic']),
    ('quad', 'rapidity', 'λ = 2√q cosh δ', 'The photon is λ = q + 1 = 2√q cosh(½ log q); matter is the same formula at imaginary rapidity.',
     ['RH.BoostRotation.vacuum_eq', 'RH.HoleRotation.photon_root']),
    ('gauge', 'rapidity', 'W₁ = sech η', 'The gauge coupling matched to degree q has Wilson weight 2√q/(q + 1) = sech(½ log q); as q → 1 it is the continuum.',
     ['RH.ClassGaugeBridge.couplingStar_spec', 'RH.YangMillsTheta.tendsto_matchedCoupling_mul_sq']),
    ('holes', 'rapidity', 'temperatures, horizon ratio', 'The Kerr/CFT temperatures of a prime\'s hole are cosh and sinh of the rapidity; its horizon ratio is q = e^{2η}.',
     ['RH.KerrCFT.photon_temps', 'RH.TensorPhysics.band_eq_horizon_ratio']),
    ('zeta', 'rapidity', 'touch ½ log p', 'A prime\'s touch is ½ log p; its periodic orbit has length log p.',
     ['RH.TouchStep.touch_eq', 'RH.KnotsPrimes.orbit_weight']),
    ('gauge', 'shtuka', 'Hecke = Wilson loops', 'The Brandt graph\'s Hecke operators act as Wilson-loop characters; every cusp mode lies below the Wilson area law.',
     ['RH.BrandtLoops.cusp_below_wilson', 'RH.WilsonEdgeODE.wilson_sandwich']),
    ('gauge', 'zeta', 'torus → ζ', 'The SU(2) lattice torus has a continuum limit whose area transform is Γ(s) ζ(2s); SU(3)\'s is Γ(s) 3^s (ζ L(χ₋₃) − ζ(2s)): its Casimir is the Eisenstein norm, and the ideals of ℤ[ω] count the lattice points.',
     ['RH.YangMillsTheta.lattice_yangMills_zeta', 'RH.EisensteinCount.mellin_su3Torus_eq']),
    ('shtuka', 'zeta', 'shtuka → L', 'The shtuka\'s Frobenius determinants are Euler factors; the two sets of proofs meet on one shtuka, under five named hypotheses.',
     ['RH.ShtukaRH.shtuka_rh', 'RH.ProofStitch.shtuka_picture_proved']),
    ('codes', 'shtuka', 'codes build rungs', 'Doubly-even self-dual codes give the even unimodular lattices of the shtuka\'s rungs; Leech counts the rank-16 gap with 691.',
     ['RH.CodeLadder.even_unimodular_of_code', 'RH.PrimeLadder.three_ladders', 'RH.Rank24Ladder.gap16_leech']),
    ('cosmos', 'codes', 'fluxes are E₈ roots', 'The vacuum\'s fluxes are roots of E₈, and E₈\'s first departure from roundness is Ramanujan\'s τ.',
     ['RH.WallLattice.fluxes_in_E8', 'RH.LisiTriality.e8_defect_eq_tau_all']),
    ('cosmos', 'table', 'Hecke wave', 'On Hartnoll–Yang\'s table a wave exists that is a Hecke eigenfunction at every prime, on Re s = ½; de Sitter is the critical line.',
     ['RH.BilliardBound.exists_hecke_wave', 'RH.HartnollTurokVacuum.vacuum_selberg', 'RH.QuaternionRung.hurwitz_hecke']),
    ('cosmos', 'zeta', 'wave → L(Sym²)', 'Every odd Hecke wave on the table has Fourier coefficients C₁ b(n) with Hecke\'s recursion and an entire completed L-function with a functional equation, which is never ζ(s − it) ζ(s + it); its Rankin–Selberg integral against E(z, σ) is ζ(σ) L(Sym², σ)/ζ(2σ) on σ > 1, so b(n) is Ramanujan on average.',
     ['RH.BilliardBound.HeckeWave.coeff_numbers', 'RH.BilliardBound.HeckeWave.fe', 'RH.BilliardBound.HeckeWave.no_global_character',
      'RH.BilliardBound.HeckeWave.rankin_symSq', 'RH.BilliardBound.HeckeWave.rankin_average']),
    ('holes', 'zeta', 'cold rung = Re s = ½', 'The half of every dimension, (D − 1)/2 = planes + ½, is the zero-temperature rung: Hawking\'s κ = Ω·2πT_R, the right temperature, the gap between the horizons and the Myers–Perry ratio − ½ all vanish exactly at D = 2, where the Frobenius swap is time reversal on Re s = ½; the left temperature\'s rapidity is s − ½, Hartnoll\'s gas converges on Re s > ½, and Turok\'s static universe is the cold hole.',
     ['RH.HawkingRungs.half_is_cold_rung', 'RH.HawkingRungs.cold_rung_wired', 'RH.HawkingRungs.kap_eq_omg_mul_tR',
      'RH.HawkingRungs.twoPi_tL_rpow', 'RH.HawkingRungs.gas_half_line', 'RH.HawkingRungs.turok_cold_iff']),
    ('placed', 'table', 'hole = point of the table', 'A hole glued with rotation is a torus whose shape is a point of the table; distance between holes is hyperbolic.',
     ['RH.HoleRotation.shape_turn', 'RH.HoleRotation.cosh_dist_holes']),
    ('zeta', 'table', 'Re s = ½', 'An eigenvalue above ¼ on the table is exactly Re s = ½.',
     ['RH.SelbergHalf.selberg_iff']),
    ('placed', 'zeta', 'one dimension per prime', 'A prime\'s hole is a loop of length log p; two primes never share one line.',
     ['RH.HolePlacement.holeBand_fundamental', 'RH.HolePlacement.short_band_two_primes']),
    ('arith', 'zeta', 'abc, Frey, Beal', 'OpenAI\'s abc is Alpöge\'s height form at ℚ and Szpiro for Frey curves; Beal lands on the shtuka\'s Szpiro line; Mordell–Weil on the tree\'s curves.',
     ['RH.AbcRow.abc_iff_height_rat', 'RH.FreyStitch.abc_iff_freySzpiro', 'RH.BealBridge.beal_on_shtuka', 'RH.MordellWeil.mordellWeil_canon']),
    ('shtuka', 'quad', 'Lee–Yang circle', 'Every Hecke gluing with reciprocity is a Lee–Yang Ising model: its zeros lie on the unit circle.',
     ['RH.HeckeLeeYang.leeYang_circle']),
    ('cosmos', 'inv', 'sheet swap m ↔ 1/m', 'Turok\'s two sheets are exchanged by m ↦ 1/m: the two roots of a Hecke quadratic, the two horizons of a hole, and in every odd characteristic one step of the supersingular graph (at 167 an edge of the Brandt matrix).',
     ['RH.SheetSwap.turok_hecke', 'RH.SheetSwap.sheet_quotient_isogenous', 'RH.InversionPath.turok_swap_is_inversion',
      'RH.InversionPath.sheet_swap_ss_iff', 'RH.InversionPath.sheet_swap_brandt_step', 'RH.InversionPath.turok_rung']),
    ('inv', 'holes', 'r ↦ a²/r', 'The inversion exchanges the two horizons of every hole; the code chain\'s hole and the Kerr module\'s hole are one.',
     ['RH.OpenAIERH.Tensor.rung_inversion', 'RH.InversionPath.kerr_inversion', 'RH.InversionPath.kerrRp_eq_rp',
      'RH.InversionPath.rung_horizons_kerrDelta']),
    ('codes', 'inv', 'bit, twist', 'The hole is the character table of the inversion and holes tensor to the codes; the inversion of 𝔽₈, as a twist, makes Golay, and its transform counts the points of a curve within Hasse\'s bound. The fivefold turn of E₈ is also a Turyn twist: three copies of E₈ glued by it are even, unimodular, rank 24 and rootless; the order-3 and order-6 parts of E₈\'s rotation are not. The same gluing takes any number of copies: four give an even rootless lattice of rank 32, and there the twist drops out. Four copies are a plaquette of plaquettes: E₈ is four planes on the corners of a plaquette, differences in the doubled copy and corner sum even; four E₈ on the corners by the same rule are the rank-32 lattice, of determinant ±1; the rule repeats at every level, and it is the parity rule of four SU(2) fluxes meeting at a face.',
     ['RH.OpenAIERH.Tensor.code_eq_tpow', 'RH.Turyn.golay_from_tensor', 'RH.TwistLadder.curve_count',
      'RH.InversionPath.hole_is_inversion_character', 'RH.InversionPath.codeMat_eq_tpow', 'RH.InversionPath.twist_is_kloosterman',
      'RH.InversionPath.golay_twist_counts_points', 'RH.InversionPath.golay_twist_hasse', 'RH.Turyn.leech_from_three_E8',
      'RH.InversionPath.fiveTurn_isTurynTwist', 'RH.InversionPath.leech_from_fivefold_turn',
      'RH.InversionPath.order_three_not_turynTwist', 'RH.InversionPath.order_six_not_turynTwist',
      'RH.InversionPath.gluedN_min', 'RH.InversionPath.four_copies_fivefold', 'RH.InversionPath.cA_plane',
      'RH.InversionPath.twist_drops_out', 'RH.InversionPath.four_e8_lattice', 'RH.InversionPath.e8_tower_min',
      'RH.InversionPath.four_cubes_glue', 'RH.InversionPath.plaquette_of_plaquettes']),
    ('inv', 'shtuka', 'Frobenius α ↦ q/α', 'On the Brandt cells the swap is Frobenius, odd exactly on the golden plane; in PSL(2, 𝔽_q) the inversion doubles the torus to the rung.',
     ['RH.SheetSwap.odd_iff_golden', 'RH.OpenAIERH.Tensor.frob_inversion_doubles', 'RH.OpenAIERH.Tensor.rung_frobenius']),
    ('quad', 'inv', 'the two roots swap', 'The inversion exchanges the two roots of X² − λX + q; on s it is s ↦ 1 − s, which is time reversal exactly on Re s = ½. The path theorem states the chain as one conjunction.',
     ['RH.SpinHalf.reflect_eq_conj_iff', 'RH.GeneralSeat.seat_iff', 'RH.InversionPath.inversion_path']),
    ('arith', 'inv', 'Frey = sheet quotient', 'The sheet-swap quotient at the modulus −B/A is the Frey curve of A + B = C, and the swap exchanges A and B; in every odd characteristic the Frey curve is supersingular exactly when its time torus is, and the supersingular cells are the Frey curves at the roots of Deuring\'s polynomial; at a good prime the curve is a hole with complex horizons the inversion exchanges; abc is fixed by the swap; Beal empties Szpiro\'s line of perfect powers, and the cold hole is the inversion\'s fixed point.',
     ['RH.SheetSwap.curves_isogenous', 'RH.FreyStitch.legendreCurve_eq_freyAB', 'RH.InversionPath.frey_is_sheet_quotient',
      'RH.InversionPath.frey_ss_iff_time_torus', 'RH.InversionPath.ss_cells_are_frey',
      'RH.InversionPath.abc_triple_step_167', 'RH.FreyStitch.freyAB_matter', 'RH.InversionPath.frey_hole_inversion',
      'RH.InversionPath.abc_height_inv', 'RH.FreyStitch.abc_iff_freySzpiro', 'RH.BealBridge.beal_on_shtuka',
      'RH.InversionPath.cold_kerr_fixed_point', 'RH.QueensKerr.triple_solution_iff']),
    ('rapidity', 'inv', 'touch ↦ −touch', 'The inversion negates the phase: the touch ½ log p of a prime\'s rung, and the golden ratio is moved by exactly 1. Under OpenAI\'s statement on π and the prime logarithms the touches are algebraically independent; under Schanuel so are log φ, e, φ^e, π.',
     ['RH.PhaseIndependence.touch_prime', 'RH.InversionPath.prime_touch_inversion', 'RH.InversionPath.golden_inversion',
      'RH.PhaseIndependence.golden_touch_eq_regulator', 'RH.PhaseIndependence.prime_touches_real_of_piPrimeLogs',
      'RH.PhaseIndependence.phi_rpow_e_of_schanuel']),
    ('arith', 'rapidity', 'Frey angles', 'The Frobenius angles of one Frey curve at distinct good ordinary primes are linearly independent with π over ℚ, and algebraically independent under OpenAI\'s logarithm statement: the transcendence statements read on the curve of a + b = c.',
     ['RH.PhaseIndependence.heckeAngles_linearIndependent', 'RH.InversionPath.frey_angles_linearIndependent',
      'RH.InversionPath.frey_angles_of_logIndependence']),
    ('zeta', 'inv', 'degree 25: X ↦ 1/X', 'One fivefold block glued to itself: 5, 25, 125, …, each level five copies of the one below joined by a fifth root, the golden pair at the bottom of every level; the degree-25 local factor is the second level, E₈ is two blocks, and the tree\'s icosian tower is the same tower as fields. The local factors of the degree-25 function in the Selberg class with zeros off the line are fixed up to sign by X ↦ 1/X. The generic one, 1 − X²⁵, carries the fifth roots of unity: two Hecke quadratics at q = 1 whose traces −φ and 1/φ satisfy λ² + λ − 1, the quadratic of T₂ on the golden plane at 167 and of the E₈ fold C⁶ + C⁻⁶ (the Elser–Sloane quasicrystal); C⁶ is a root of the local factor; the golden quadratics divide 1 − X^d exactly when 5 divides d. The paper\'s own inequalities also hold at degrees 27, 29, 31: the fold is in the factor, it is not what moves the zeros. Its nodes n^(1/25)/N² are spaced by volume, with ratios outside ℚ(√5) and no least gap: not E₈ shells and not a cut-and-project set; E₈ under C⁶ is two copies of the companion of Φ₅. On Turok\'s modulus the root of unity e^{2πi/n} is the ladder value 4cos²(π/n), φ² at n = 5.',
     ['SelbergZeros.Paper.degree25_counterexample', 'SelbergZeros.P_reciprocal', 'RH.InversionPath.selberg_generic_factor',
      'RH.Connect.BrandtGolden.brandt_golden_poly_gold1', 'RH.Connect.E8Arithmetic.goldE8_golden_conceptual',
      'RH.Connect.E8Arithmetic.golden_of_cyclotomic_five', 'RH.InversionPath.fold_of_golden_root',
      'RH.InversionPath.e8_fold_in_local_factor', 'RH.InversionPath.e8_two_copies_of_phi5',
      'RH.InversionPath.node_volume', 'RH.InversionPath.node_ratio_not_golden', 'RH.InversionPath.nodes_accumulate',
      'RH.InversionPath.layer_factor', 'RH.InversionPath.golden_pair_every_layer', 'RH.InversionPath.frobenius_two_order',
      'RH.IcosianTower.two_order', 'RH.IcosianTower.towerRung_succ', 'RH.InversionPath.fractal_tower',
      'RH.InversionPath.golden_divides_iff',
      'RH.InversionPath.turokX_root_of_unity', 'RH.InversionPath.turokX_fifth', 'RH.InversionPath.degree25_golden']),
    ('arith', 'quad', 'Beal = local RH', 'Beal\'s conjugation branch inverts a Satake ratio exactly within the Ramanujan bound, and at p > 1 exactly when every zero of 1 − a p^{−s} + p p^{−2s} lies on Re s = ½: at the Brandt eigenvalues of every odd level, at the Frey curve\'s good primes, and for Δ, where it is Deligne at p. The tree\'s DeligneBound is Δ\'s local Riemann hypothesis at every prime and LehmerTau is Beal\'s admissibility of Δ\'s Satake ratios; both hold below 50, with τ certified on the tree\'s own tau.',
     ['RH.SpectralShtuka.conj_inv_ratio_iff_local_rh', 'RH.SpectralShtuka.deligneBound_iff_local_rh',
      'RH.SpectralShtuka.lehmerTau_iff_admissible', 'RH.SpectralShtuka.brandt_local_rh', 'RH.SpectralShtuka.frey_local_rh',
      'RH.SpectralShtuka.fastEta_47', 'RH.SpectralShtuka.delta_local_rh_lt_fifty']),
    ('arith', 'shtuka', 'Beal\'s flags = legs', 'A flag of OpenAI\'s Beal spectral inequality is a one-leg modification of ℤ², and fitting it is lying in its lattice; Beal\'s stability term is a slope deficit, all the flags are one modification, balanced with ∞ as a leg exactly at exp(−Σ w); his local height is the saturation\'s local degree, and at the Frey discriminant the sum is the Frey modification; by the product formula each leg is paid for at ∞, w·c ≤ S + j/2.',
     ['RH.SpectralShtuka.flagMod_degChange', 'RH.SpectralShtuka.fits_mem', 'RH.SpectralShtuka.stable_summand_general',
      'RH.SpectralShtuka.stable_sum_flagsMod', 'RH.SpectralShtuka.flagsInf_balancedInf_iff', 'RH.SpectralShtuka.sum_delta_rat',
      'RH.SpectralShtuka.freyMod_eq_gcdMod', 'RH.SpectralShtuka.weight_mul_c_le']),
    ('arith', 'inv', 'inverse-stable = hole', 'Beal\'s inverse-stable ratio sets are the holes: every ring map fixes or swaps a Satake pair, so its ratios are inverse-stable for every shape root; the Frey curve\'s ratios at a good prime are an admissible set for his bound; on the hole the inversion and complex conjugation both invert the horizon ratio.',
     ['RH.SpectralShtuka.satake_inverseStable', 'RH.SpectralShtuka.frey_ratios', 'RH.SpectralShtuka.matter_ratio_inversion',
      'RH.SpectralShtuka.matter_ratio_conj']),
    ('arith', 'rapidity', 'Schanuel at the root', 'OpenAI\'s Schanuel gives their other three transcendence statements; under it the Frobenius angles of one Frey curve, and Δ\'s angles at the primes below 50, are algebraically independent with π.',
     ['RH.FourRows.logIndependence_of_schanuel', 'RH.FourRows.schanuel_root', 'RH.FourRows.frey_angles_of_schanuel',
      'RH.SpectralShtuka.delta_phases_algebraic_of_schanuel_lt_fifty']),
    ('arith', 'zeta', 'Beal, BSD, Γ_ℂ', 'Beal\'s constant is the completed Dedekind zeta\'s log-derivative at 1 per degree (θ is ½ Γ_ℂ\'/Γ_ℂ(1)); Beal and abc leave finitely many Fermat–Catalan triples, each with one square; Fermat for cubes gives the rank of y² = x³ − 432; Beal\'s heights give the abc and BSD heights.',
     ['RH.SpectralShtuka.theta_eq_gamma', 'RH.SpectralShtuka.beal_constant_eq_alpoge', 'RH.FourRows.fermat_catalan_beal',
      'RH.FourRows.rank_fermatCubic', 'RH.SpectralShtuka.naiveHeight_eq_sub_delta', 'RH.SpectralShtuka.absoluteLogHeight_eq_sub_delta']),
    ('arith', 'shtuka', 'Ramanujan\'s 691', 'Ramanujan\'s congruence makes 691 divide τ(p) only at p ≡ −1 (mod 691), so Lehmer and Beal\'s admissible branch hold at every other prime and below 1381, and the proof\'s Lehmer node is one residue class; Deligne is the Ramanujan window of the rank-16 gap, and the D16⁺ count\'s 691 is Ramanujan\'s, and on the lattices\' own counts, with Witt\'s classification in rank 16 proved, the picture needs CountCL (now one Hecke relation, SchottkyEigen), Deligne\'s ρ_Δ, Deligne\'s bound and the one class.',
     ['RH.SpectralShtuka.tau_ne_zero_of_ne_neg_one', 'RH.SpectralShtuka.tau_ne_zero_lt_1381',
      'RH.SpectralShtuka.lehmerTau_iff_class', 'RH.SpectralShtuka.shtuka_picture_of_beal_class',
      'RH.SpectralShtuka.deligne_at_iff_window', 'RH.SpectralShtuka.ramanujan_of_countCL',
      'RH.SpectralShtuka.shtuka_picture_lattices', 'RH.SpectralShtuka.deligne_at_iff_lattice_window',
      'RH.SpectralShtuka.shtuka_picture_genus', 'RH.SpectralShtuka.nbCount_eq_ramanujan_genus']),
    ('table', 'zeta', 'tones = zeros of ζ, halved', 'The Lax–Phillips system of the modular surface, built from the waves entering and leaving its cusp, has as tones exactly ρ/2 − ½ over the zeros of ζ; the Riemann hypothesis is that every tone dies at e^(−τ/4).',
     ['RH.WaveSystem.surface_isEigen_iff_zeta', 'RH.WaveSystem.surface_rh_iff_vertical', 'RH.WaveSystem.continuous_spectrum']),
    ('holes', 'zeta', 'a pair of primes = a hole', 'Read as a Hecke hole at the number pq, two primes p < q have their horizons at p/2 and q/2, past the edge; Kuznetsov\'s phase at the pair is the hole\'s distance from extremal.',
     ['RH.TwinLink.pair_hole_factor', 'RH.TwinLink.phase_is_extremality', 'RH.TwinLink.three_holes_one_spin']),
    ('codes', 'holes', 'the codes on the edge', 'Every Walsh coefficient of the Golay twist over 𝔽₈ is a hole at q = 8 with no real horizon, while every pair of distinct primes is past the edge.',
     ['RH.TwinLink.golay_twist_hole', 'RH.TwinLink.pair_past_edge']),
    ('codes', 'zeta', 'icosians = 120 ζ_K(s) ζ_K(s − 1)', 'Over the ideals of ℚ(√5) the icosian counts have the Dirichlet series 120 ζ_K(s) ζ_K(s − 1), and every shell of E₈ is a sum of golden divisor sums.',
     ['RH.GoldenLadder.lseries_icosian_ideals', 'RH.GoldenLadder.e8_shell_golden', 'RH.GoldenLadder.count_tp']),
    ('shtuka', 'gauge', 'curvature = a mass gap', 'One step of the Ricci flow on the 167 network weighs its bonds by their curvature, and Dirac\'s hop between copies of the network then has a gap 2h/(3√5), kept with Wilson\'s term.',
     ['RH.ThesisDirac.curvature_gap', 'RH.ThesisDirac.gap_in_every_field']),
    ('shtuka', 'table', 'two echoes', 'Serre\'s ray of GL₂(𝔽_q[t]) is a network with one end; its echo is ξ_q(2s − 1)/ξ_q(2s), of size one on Re s = ½, as φ is on the modular surface.',
     ['RH.OpenEnd.ray_zeta', 'RH.OpenEnd.two_echoes']),
    ('table', 'holes', 'the drum rings at a horizon', 'Every tone of the modular surface has real part (r₋ − M)/2, half the inner-horizon depth of the Kerr hole of mass 1 and spin √3/2, the photon\'s rung; the lattice generator\'s resonances are the same tones moved by ½.',
     ['RH.WaveSystem.surface_spectrum_inner_depth', 'RH.WaveSystem.surface_isEigen_iff_res']),
    ('shtuka', 'table', 'one Lax–Phillips theorem', 'The 167 network with Serre\'s ray hung on one loop has the modular surface\'s theorem: its tones are exactly the zeros of its echo inside the disc, and its photon puts one condition on what comes in, as the constant wave does on the surface.',
     ['RH.WaveSystem.TrackJ2.modularSpectrum_167', 'RH.WaveSystem.TrackJ2.photon_constraint_167']),
    ('zeta', 'holes', 'the parity sign on the holes', 'For squarefree N the Möbius signs of the divisors are an eigenvector of Fricke\'s swap of a level\'s holes, with eigenvalue μ(N), and the sign of a twin pair is the sign at its twin level.',
     ['RH.TwinPrime.level_fricke_moebius', 'RH.TwinPrime.twin_parity_level']),
    ('arith', 'zeta', 'the twin parity is a rank parity', 'For odd n with n(n + 2) squarefree, μ(n) μ(n + 2) is exactly the product of the local signs at the nodes of the twin Frey curve y² = x(x − n)(x + 2); its L-function has sign (−1)^rank by modularity and weakBSD; with the classical local root numbers μ(n) μ(n + 2) = −(−2/n)(−1)^rank, so the parity input of the twin prime problem is the parity of these ranks.',
     ['RH.FreyChain.twin_parity_nodes', 'RH.FreyChain.twinFrey_sign', 'RH.FreyChain.twin_parity_rank', 'RH.FreyChain.twinParityZ_iff_ranks', 'RH.TwinPrime.no_polynomial_character']),
    ('holes', 'gauge', 'one crossing theorem', 'At fixed mass a spinning hole in 2n + 2 dimensions curves like the vortex pencil r²‖y‖² − ‖b P y‖²: its opening b² = r² is the resonance of the stretching theorem, which counts its unstable directions as it counts stretched lines and the gap step\'s.',
     ['RH.HoleStretch.bend_eq_pencil', 'RH.HoleStretch.count_by_crossing', 'RH.IndexFlow.not_hasNeg_of_crossing', 'RH.IndexFlow.gap_of_stretch_bound']),
    ('shtuka', 'zeta', 'Beal on the proof', 'With Beal\'s two conditions on Δ in place of Deligne and Lehmer the proof\'s shtuka picture follows, given three more inputs (Ward balance, CountCL and Deligne\'s representation of Δ); below 50 its whole Δ side holds with no hypothesis, the rank-16 gap at least the Ramanujan touch.',
     ['RH.SpectralShtuka.shtuka_picture_of_beal', 'RH.SpectralShtuka.shtuka_picture_below_fifty',
      'RH.SpectralShtuka.massGap_rank16_lt_fifty', 'RH.SpectralShtuka.gap16_touch_of_beal']),
]

# statements built in the tree after the last regeneration of dag/graph.jsonl: name -> module. Each is checked in its
# module's source; once the graph has it, the graph's row is used.
SINCE_GRAPH = {n: 'Vendor.Whole.Dec24.InversionPath.' + m for m, ns in {
    'HoleJoin': ['kerrRp_eq_rp', 'rung_horizons_kerrDelta', 'kerr_inversion', 'turok_swap_is_inversion', 'hole_is_inversion_character'],
    'SheetStep': ['sheet_swap_brandt_step'],
    'CodeJoin': ['codeMat_eq_tpow'],
    'TwistJoin': ['twist_is_kloosterman', 'golay_twist_counts_points', 'golay_twist_hasse'],
    'Path': ['turok_rung', 'inversion_path'],
    'ArithJoin': ['frey_is_sheet_quotient', 'abc_triple_step_167', 'frey_hole_inversion', 'abc_height_inv', 'cold_kerr_fixed_point',
                  'prime_touch_inversion', 'golden_inversion', 'frey_angles_linearIndependent', 'frey_angles_of_logIndependence'],
    'EveryLevel': ['sheet_swap_ss_iff', 'frey_ss_iff_time_torus', 'ss_cells_are_frey'],
    'Degree25': ['selberg_generic_factor', 'golden_divides_iff', 'turokX_root_of_unity', 'turokX_fifth', 'degree25_golden',
                 'fold_of_golden_root', 'e8_fold_in_local_factor'],
    'Nodes': ['e8_two_copies_of_phi5', 'node_volume', 'node_ratio_not_golden', 'nodes_accumulate'],
    'Tower': ['layer_factor', 'golden_pair_every_layer', 'frobenius_two_order', 'fractal_tower'],
    'Gluings': ['fiveTurn_isTurynTwist', 'leech_from_fivefold_turn', 'order_three_not_turynTwist', 'order_six_not_turynTwist'],
    'Copies': ['gluedN_min', 'four_copies_fivefold'],
    'FourCorners': ['cA_plane', 'twist_drops_out', 'four_e8_lattice', 'e8_tower_min', 'four_cubes_glue', 'plaquette_of_plaquettes'],
}.items() for n in ('RH.InversionPath.' + x for x in ns)}
SINCE_GRAPH['RH.MordellWeil.mordellWeil_canon'] = 'Vendor.Whole.Dec19.MordellWeil.RankDoor'
SINCE_GRAPH['RH.QueensKerr.triple_solution_iff'] = 'Vendor.Whole.Dec23.QueensKerr.HoleTriple'
for _m, _ns in {
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralShtuka': ['flagMod_degChange', 'fits_mem', 'sum_delta_rat'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralLegs': ['stable_summand_general', 'stable_sum_flagsMod', 'flagsInf_balancedInf_iff'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralInversion': ['satake_inverseStable', 'frey_ratios', 'matter_ratio_inversion',
                                                            'matter_ratio_conj'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralInfinity': ['weight_mul_c_le'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralJoins': ['conj_inv_ratio_iff_local_rh', 'freyMod_eq_gcdMod',
                                                        'naiveHeight_eq_sub_delta', 'absoluteLogHeight_eq_sub_delta'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralLevels': ['deligneBound_iff_local_rh', 'lehmerTau_iff_admissible',
                                                         'brandt_local_rh', 'frey_local_rh'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralConstants': ['theta_eq_gamma', 'beal_constant_eq_alpoge'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralTau47': ['fastEta_47'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralDeltaFifty': ['delta_local_rh_lt_fifty'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralRungs': ['massGap_rank16_lt_fifty', 'gap16_touch_of_beal'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralProof': ['shtuka_picture_of_beal', 'shtuka_picture_below_fifty',
                                                        'delta_phases_algebraic_of_schanuel_lt_fifty'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralLehmer': ['tau_ne_zero_of_ne_neg_one', 'tau_ne_zero_lt_1381',
                                                         'lehmerTau_iff_class', 'shtuka_picture_of_beal_class',
                                                         'deligne_at_iff_window', 'ramanujan_of_countCL'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralLattices': ['shtuka_picture_lattices', 'deligne_at_iff_lattice_window'],
    'Vendor.Whole.Dec24.SpectralShtuka.SpectralWitt': ['shtuka_picture_genus', 'nbCount_eq_ramanujan_genus'],
}.items():
    for _n in _ns:
        SINCE_GRAPH['RH.SpectralShtuka.' + _n] = _m
for _n in ['logIndependence_of_schanuel', 'schanuel_root', 'frey_angles_of_schanuel', 'fermat_catalan_beal', 'rank_fermatCubic']:
    SINCE_GRAPH['RH.FourRows.' + _n] = 'Vendor.Whole.Dec24.FourRows.FourRows'

LABEL_T = {('codes', 'quad'): 0.2, ('cosmos', 'zeta'): 0.3, ('cosmos', 'inv'): 0.3, ('inv', 'holes'): 0.75, ('inv', 'shtuka'): 0.7,
           ('arith', 'inv'): 0.12, ('arith', 'rapidity'): 0.25, ('zeta', 'inv'): 0.2, ('arith', 'quad'): 0.35,
           ('arith', 'shtuka'): 0.4, ('shtuka', 'zeta'): 0.6}   # where along a link its label sits, when the middle is taken

HUBS = {'quad': ('The Hecke quadratic', 'X² − λX + q'), 'rapidity': ('The rapidity', 'η = ½ log q'), 'table': ('The table', 'PGL₂(ℤ)\\ℍ'),
        'inv': ('The inversion', 'u ↦ u⁻¹')}
POS = {'zeta': (500, 62), 'quad': (500, 300), 'rapidity': (335, 445), 'table': (665, 445),
       'gauge': (120, 200), 'holes': (880, 200), 'shtuka': (120, 450), 'codes': (230, 630), 'arith': (850, 62),
       'placed': (770, 630), 'cosmos': (880, 450), 'inv': (500, 628)}



SITE = 'https://latticedefect.github.io/unified-field-lean/'


def md(t, local=()):
    """Inline markdown of README.md to HTML: code, bold, italics, links, <br>. A link to the site is a page beside this one; a file of the repository is
    ../../ of it; a README anchor is a section of this page when it is in `local`, and the README itself when it is not."""
    t = html.escape(t.replace('\\|', '|'), quote=False).replace('&lt;br&gt;', '<br>')
    kept = []
    t = re.sub(r'`([^`]+)`', lambda m: kept.append(('<code class="s">' if len(m.group(1)) < 17 else '<code>') + m.group(1) + '</code>') or f'\x00{len(kept) - 1}\x00', t)
    t = re.sub(r'\*\*([^*]+)\*\*', r'<b>\1</b>', t)
    t = re.sub(r'(?<![*\w])\*([^*\s][^*]*)\*(?![*\w])', r'<i>\1</i>', t)

    def link(m):
        u = m.group(2)
        if u.startswith('#'):
            u = u if u[1:] in local else {'#where-it-stands': '#stands', '#milestones': '#milestones'}.get(u, '../../README.md' + u)
        else:
            u = u[len(SITE):] if u.startswith(SITE) else u if u.startswith('http') else '../../' + u
        return f'<a href="{u}">{m.group(1)}</a>'
    t = re.sub(r'\[([^\]]+)\]\(([^)\s]+)\)', link, t)
    return re.sub('\x00(\\d+)\x00', lambda m: kept[int(m.group(1))], t)


def readme_section(title):
    """The body of README.md's section `## title`. Every Lean name in it is looked up in the sources, or the generator stops."""
    home = {'Milestones': 'docs/record/milestones.md', 'Where it stands': 'docs/record/standing.md'}.get(title, 'README.md')   # README's until 2027-01-01
    text = open(P(*home.split('/')), encoding='utf-8').read()
    if home != 'README.md':   # their links are written from docs/record/; this page wants them from the root, as README's are
        text = re.sub(r'\]\((?!https?:|#)([^)\s]+)\)', lambda m: '](' + os.path.normpath(os.path.join('docs/record', m.group(1))) + ')', text)
    m = re.search(r'^## ' + re.escape(title) + r'\n(.*?)(?=^## |\Z)', text, re.S | re.M)
    if not m:
        sys.exit(f'overview: README.md has no section "{title}"')
    names = {n for n in re.findall(r"`([A-Za-z_][\w.']*)`", m.group(1)) if '.' in n or re.search('[a-z][A-Z]', n) or '_' in n}
    last = {n: n.split('.')[-1] for n in names if n not in ('RH.OpenaiLawBridge', 'RiemannHypothesis') and not re.fullmatch(r'[A-Za-z]_\w', n)}   # `T_ℓ` is a symbol
    hits = subprocess.run(['git', 'grep', '--untracked', '-hoE', r'(theorem|lemma|def|abbrev|structure) [^ ({:]*(' + '|'.join(sorted(set(last.values()))) + r')([ ({:]|$)', '--', 'Physics.lean', 'Vendor/Whole', 'Theorems', 'Definitions',
                           'Ports/OpenaiErh/OAI/NumberTheory', 'Ports/AxiomWeil/Weil/LeanEval'], capture_output=True, text=True, cwd=ROOT).stdout
    seen = {h.split()[1].split('.')[-1].strip('({:') for h in hits.splitlines() if len(h.split()) > 1}
    lost = sorted(n for n, k in last.items() if k not in seen)
    if lost:
        sys.exit(f'overview: README.md section "{title}" names Lean statements not found in the sources: {lost}')
    return m.group(1)


def milestones():
    """docs/record/milestones.md's section "Milestones": the major ones, a numbered list, and the minor ones, a list by subject; their items' sub-points; and the paragraph after them."""
    body = readme_section('Milestones').strip()
    out = []
    body = re.sub(r'\n\s*\n(?=   [^\s-])', '\n\x01', body)   # a paragraph set in under an item belongs to the item
    for b in re.split(r'\n\s*\n', body):
        if b.startswith('### '):
            out.append(f'<h3>{md(b[4:].strip())}</h3>')
            continue
        if not re.match(r'^(\d+\. |- )', b):
            out.append('<p class="pr">' + md(' '.join(b.split())) + '</p>')
            continue
        items = []                                     # [text lines, [sub-points, each a list of lines], [paragraphs, each a list of lines]]
        for line in b.split('\n'):
            if re.match(r'^(\d+\. |- )', line):
                items.append([[line.split(' ', 1)[1]], [], []])
            elif line.startswith('\x01') and items:
                items[-1][2].append([line[1:].strip()])
            elif line.startswith('  ') and items and items[-1][2]:
                items[-1][2][-1].append(line.strip())
            elif re.match(r'^   - ', line):
                items[-1][1].append([line[5:]])
            elif line.startswith('     ') and items and items[-1][1]:
                items[-1][1][-1].append(line.strip())
            elif line.startswith('  ') and items:
                items[-1][0].append(line.strip())
            else:
                sys.exit(f'overview: README.md "Milestones": a line the list cannot hold: {line!r}')
        tag = 'ol' if b[0].isdigit() else 'ul'
        out.append(f'<{tag} class="ms">')
        for text, subs, paras in items:
            out.append('<li>' + md(' '.join(text)))
            if subs:
                out.append('<ul>' + ''.join('<li>' + md(' '.join(s)) + '</li>' for s in subs) + '</ul>')
            out.append(''.join('<p>' + md(' '.join(p)) + '</p>' for p in paras) + '</li>')
        out.append(f'</{tag}>')
    return ''.join(out)


def slug(t):
    """GitHub's anchor of a heading."""
    return re.sub(r'[^\w\- ]', '', t.lower()).strip().replace(' ', '-')


def check_links(text):
    """Every file README.md links to exists, and a Lean name that is the text of a link to a Lean file is declared in it, as last committed: the links
    lead to GitHub, and a file may be half way through a change here."""
    def source(f):
        r = subprocess.run(['git', 'show', 'HEAD:' + f], capture_output=True, text=True, cwd=ROOT)
        return r.stdout if r.returncode == 0 else open(P(*f.split('/')), encoding='utf-8').read()
    lost = []
    for label, u in re.findall(r'\[([^\]]+)\]\(([^)\s]+)\)', text):
        if u.startswith(('#', 'http')):
            continue
        f = u.split('#')[0]
        if not os.path.exists(P(*f.split('/'))):
            lost.append(u)
        elif f.endswith('.lean') and re.fullmatch(r'`[\w.\']+`', label):
            n = label.strip('`').split('.')[-1]
            if n != 'lean' and not re.search(r'(theorem|lemma|def|abbrev|structure|class) (\S*\.)?' + re.escape(n) + r'(?![\w\'])', source(f)):
                lost.append(f'{n} in {u}')
    if lost:
        sys.exit(f'overview: README.md links to what is not there: {lost}')


def flow(src):
    """README.md's map, a mermaid flowchart drawn from left to right, as SVG: a column for each step away from the inputs, each box level with what it
    leads to. A line A --> B is thin, A ===|X| B is a join with its letter, A -.-> B is dotted."""
    label = {m[0]: m[1] for m in re.findall(r'^\s*(\w+)\["(.*)"\]\s*$', src, re.M)}
    edge = [(a, kind, (x or '').strip('"'), b) for a, kind, x, b in re.findall(r'^\s*(\w+) (-->|===|-\.->)(?:\|([^|]*)\|)? (\w+)\s*$', src, re.M)]
    cls = {n: c for ns, c in re.findall(r'^\s*class (\S+) (\w+)\s*$', src, re.M) for n in ns.split(',')}
    if not label or {n for a, _, _, b in edge for n in (a, b)} - set(label) or set(label) - set(cls):
        sys.exit('overview: README.md\'s map has a line this drawing cannot read')
    col = {n: 0 for n in label}
    for _ in label:
        for a, _, _, b in edge:
            col[b] = max(col[b], col[a] + 1)
    kids = {n: [b for a, _, _, b in edge if a == n] for n in label}
    roots = [n for n in label if not any(b == n for _, _, _, b in edge)]
    W, GX, GY, LH = 236, 74, 18, 17

    def lines(n):
        head, body = re.match(r'<b>(.*?)</b><br/>(.*)', label[n]).groups()
        out = ['']
        for w in body.split():
            if len(out[-1]) + len(w) + 1 > 32:
                out.append(w)
            else:
                out[-1] = (out[-1] + ' ' + w).strip()
        return head, out
    T = {n: lines(n) for n in label}
    H = {n: 34 + LH * len(T[n][1]) for n in label}
    low, Y = collections.Counter(), {}

    def put(n):                                          # children first, then the box at the middle of them, never above the last box of its column
        for k in kids[n]:
            if k not in Y:
                put(k)
        mid = sum(Y[k] + H[k] / 2 for k in kids[n]) / len(kids[n]) - H[n] / 2 if kids[n] else low[col[n]]
        Y[n] = max(mid, low[col[n]])
        low[col[n]] = Y[n] + H[n] + GY
    for r in roots:
        put(r)
    for n in 2 * sorted(label, key=lambda n: -col[n]):   # a box with one source stands level with it when nothing is in the way; twice, since one moves aside for another
        src_ = [a for a, _, _, b in edge if b == n]
        if len(src_) == 1 and not kids[n] and sum(1 for a, _, _, _ in edge if a == src_[0]) == 1:
            y = Y[src_[0]] + H[src_[0]] / 2 - H[n] / 2
            if all(m == n or col[m] != col[n] or y + H[n] <= Y[m] or Y[m] + H[m] <= y for m in label):
                Y[n] = y
    X = {n: 2 + col[n] * (W + GX) for n in label}
    w, h = max(X.values()) + W + 2, max(Y[n] + H[n] for n in label) + 4
    o, tags = [], []
    for a, kind, x, b in edge:
        x1, y1, x2, y2 = X[a] + W, Y[a] + H[a] / 2 + 2, X[b], Y[b] + H[b] / 2 + 2
        c = {'-->': 'e1', '===': 'e2', '-.->': 'e3'}[kind]
        o.append(f'<path class="{c}" marker-end="url(#fa)" d="M{x1:.0f} {y1:.0f}C{x1 + GX / 2:.0f} {y1:.0f} {x2 - GX / 2:.0f} {y2:.0f} {x2 - 3:.0f} {y2:.0f}"/>')
        if x:
            r = 11 if len(x) == 1 else 15
            tags.append(f'<rect class="tg" x="{x2 - 22 - r:.0f}" y="{y2 - 10:.0f}" width="{2 * r}" height="20" rx="10"/><text class="tt" x="{x2 - 22:.0f}" y="{y2 + 4.5:.0f}">{x}</text>')
    for n in label:
        head, body = T[n]
        o.append(f'<g class="b-{cls[n]}"><rect x="{X[n]}" y="{Y[n] + 2:.0f}" width="{W}" height="{H[n]}" rx="8"/><text class="h" x="{X[n] + 12}" y="{Y[n] + 21:.0f}">{head}</text>'
                 + ''.join(f'<text x="{X[n] + 12}" y="{Y[n] + 40 + LH * i:.0f}">{t}</text>' for i, t in enumerate(body)) + '</g>')
    return (f'<div class="flow"><svg viewBox="0 0 {w:.0f} {h:.0f}" role="img" aria-label="How the main results are connected"><defs><marker id="fa" viewBox="0 0 8 8" refX="6" refY="4" '
            f'markerWidth="7" markerHeight="7" markerUnits="userSpaceOnUse" orient="auto"><path d="M0 0L8 4L0 8z"/></marker></defs>{"".join(o)}{"".join(tags)}</svg></div>')


def readme():
    """README.md as the page's sections, in its order, and the links to them: its own line of contents. Headings have GitHub's anchors."""
    text = open(P('README.md'), encoding='utf-8').read()
    check_links(text)
    top, *secs = re.split(r'^## ', text, flags=re.M)
    here = {slug(h) for h in re.findall(r'^#{2,3} (.+)$', text, re.M)}
    top = [b for b in re.split(r'\n\s*\n', top.strip()) if not b.startswith('# ')]
    nav = next(b for b in top if b.startswith('[') and '](#' in b)
    lead = ''.join(f'<p class="lead">{md(b, here)}</p>' for b in top if b != nav)
    cells = lambda r: [c.strip() for c in re.split(r'(?<!\\)\|', r.strip()[1:-1])]
    out = []
    for sec in secs:
        title, body = sec.split('\n', 1)
        o = [f'<section id="{slug(title)}" class="rd"><h2>{md(title.strip(), here)}</h2>']
        fences = []
        body = re.sub(r'^```(\w*)\n(.*?)^```$', lambda m: fences.append((m.group(1), m.group(2))) or f'\x01{len(fences) - 1}', body, flags=re.S | re.M)
        for b in re.split(r'\n[ \t]*\n', body.strip()):
            if b.startswith('\x01'):
                lang, code = fences[int(b[1:])]
                o.append(flow(code) if lang == 'mermaid' else f'<pre>{html.escape(code.rstrip(), quote=False)}</pre>')
            elif b.startswith('### '):
                o.append(f'<h3 id="{slug(b[4:])}">{md(b[4:].strip(), here)}</h3>')
            elif b.startswith('|'):
                rows = [cells(r) for r in b.split('\n')]
                if len({len(r) for r in rows}) != 1:
                    sys.exit(f'overview: README.md, "{title.strip()}": a table whose rows differ in length')
                head = '<tr>' + ''.join(f'<th>{md(c, here)}</th>' for c in rows[0]) + '</tr>'
                o.append(f'<div class="tblw"><table class="stands c{len(rows[0])}{"" if rows[0][0] else " lettered"}">{head}'
                         + ''.join('<tr>' + ''.join(f'<td>{md(c, here)}</td>' for c in r) + '</tr>' for r in rows[2:]) + '</table></div>')
            elif re.match(r'- |\d+\. ', b):
                tag, items = 'ol' if b[0].isdigit() else 'ul', []     # an item is its lines, then its sub-points, each its lines
                for line in b.split('\n'):
                    if re.match(r'- |\d+\. ', line):
                        items.append([[line.split(' ', 1)[1]], []])
                    elif re.match(r'\s+- ', line):
                        items[-1][1].append([line.strip()[2:]])
                    else:
                        (items[-1][1][-1] if items[-1][1] else items[-1][0]).append(line.strip())
                o.append(f'<{tag} class="ms">' + ''.join('<li>' + md(' '.join(t), here) + ('<ul>' + ''.join('<li>' + md(' '.join(x), here) + '</li>' for x in sub) + '</ul>' if sub else '') + '</li>'
                                                         for t, sub in items) + f'</{tag}>')
            elif b.startswith('  ') and o[-1].endswith(('</li></ul>', '</li></ol>')):     # a paragraph set in under an item belongs to the item
                o[-1] = o[-1][:-10] + '<p>' + md(' '.join(b.split()), here) + '</p>' + o[-1][-10:]
            else:
                o.append('<p>' + md(' '.join(b.split()), here) + '</p>')
        out.append(''.join(o) + '</section>')
    return lead + '\n\n'.join(out), ''.join(f'<a href="{u}">{t}</a>' for t, u in re.findall(r'\[([^\]]+)\]\((#[^)]+)\)', nav) if u != '#overview')


def dress(s):
    """The site's menu, strip and foot on this page alone, as viewer_nav.main puts them on every page; the other pages are left as they are."""
    page = 'overview.html'
    s = viewer_nav.MENU.sub(lambda m: m.group(1) + ' class="vpages"' + m.group(2) + viewer_nav.nav_for(page) + m.group(4), s)
    s = viewer_nav.frame(page, s)
    i = s.index('</head>')
    s = s[:i] + viewer_nav.CSS + s[i:]
    j = s.rindex('</body>')
    return s[:j] + viewer_nav.JS + s[j:]


def standing():
    """docs/record/standing.md's section "Where it stands": its paragraphs and its tables. Every Lean name in it is looked up in the sources, or the generator stops."""
    body = readme_section('Where it stands')
    out = []
    for b in re.split(r'\n\s*\n', body.strip()):
        if b.startswith('|'):
            rows = [[c.strip() for c in re.split(r'(?<!\\)\|', r.strip().strip('|'))] for r in b.split('\n')]
            out.append('<div class="tblw"><table class="stands"><tr>' + ''.join(f'<th>{md(c)}</th>' for c in rows[0]) + '</tr>'
                       + ''.join('<tr>' + ''.join(f'<td>{md(c)}</td>' for c in r) + '</tr>' for r in rows[2:]) + '</table></div>')
        elif b.startswith('**') and b.rstrip().endswith('**'):
            out.append('<h3>' + md(b.strip().strip('*').rstrip('.')) + '</h3>')
        else:
            out.append('<p class="pr">' + md(' '.join(b.split())) + '</p>')
    return ''.join(out)


def pages():
    """Every page of the site as a card, by section, from viewer_nav.SECTIONS."""
    out = []
    for key, title, what, ps in viewer_nav.SECTIONS:
        cards = ''.join(f'<a class="pg" href="{h}"><b>{html.escape(t)}</b><span class="vk vk-{k}">{viewer_nav.KIND[k]}</span><span class="ln2">{line}</span></a>'
                        for h, t, k, line in ps if h != 'overview.html')
        out.append(f'<h3>{html.escape(title)}</h3><p class="pr">{html.escape(what)}</p><div class="pgs">{cards}</div>')
    return ''.join(out)


def main():
    G = {(j := json.loads(l))['name']: j for l in open(P('dag', 'graph.jsonl'), encoding='utf-8') if l.strip()}
    R = {(j := json.loads(l))['name']: j for l in open(P('dag', 'routes.jsonl'), encoding='utf-8') if l.strip()}
    # resolve the statements; '*suffix' picks the one statement with that last component in an area's namespaces
    missing, links = [], []
    for a, b, lab, sent, names in LINKS:
        got = []
        for n in names:
            if n.startswith('*'):
                hit = [x for x in G if x.endswith('.' + n[1:]) and x.startswith('RH.BsdRank')]
                n = hit[0] if hit else n
            if n not in G and n in SINCE_GRAPH:
                src = P(*SINCE_GRAPH[n].split('.')) + '.lean'
                short = n.rsplit('.', 1)[1]
                if os.path.exists(src) and ('theorem ' + short + ' ') in open(src, encoding='utf-8').read().replace('\n', ' '):
                    got.append({'n': n, 'm': SINCE_GRAPH[n], 'open': False, 'since': True})
                    continue
            if n not in G:
                missing.append(n)
                continue
            r = R.get(n, {})
            got.append({'n': n, 'm': G[n]['module'], 'open': bool(r.get('open'))})
        links.append({'a': a, 'b': b, 'l': lab, 's': sent, 'L': got, 't': LABEL_T.get((a, b), 0.5)})
    if missing:
        sys.exit(f'overview: statements not on the map: {missing}')
    # areas by longest namespace prefix
    pref = sorted(((p, k) for k, _, _, ps in AREAS for p in ps), key=lambda x: -len(x[0]))
    def area(ns):
        for p, k in pref:
            if ns == p or (p != 'RH' and ns.startswith(p + '.')):
                return k
        return None
    ar = {n: area(g['namespace']) for n, g in G.items()}
    count = collections.Counter(v for v in ar.values() if v)
    edges = collections.Counter()
    for n, g in G.items():
        a = ar[n]
        for d in g['deps']:
            b = ar.get(d)
            if a and b and a != b:
                edges[tuple(sorted((a, b)))] += 1
    data = {'areas': [{'k': k, 't': t, 'page': pg, 'ns': ps, 'c': count.get(k, 0)} for k, t, pg, ps in AREAS],
            'hubs': {k: {'t': t, 's': s} for k, (t, s) in HUBS.items()}, 'pos': POS, 'links': links,
            'edges': [{'a': a, 'b': b, 'c': c} for (a, b), c in sorted(edges.items(), key=lambda x: -x[1])],
            'total': len(G)}
    css = open(P('scripts', 'towerbenchview.py'), encoding='utf-8').read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = sys.argv[1] if len(sys.argv) > 1 else P('dag', 'viewer', 'overview.html')
    body, nav = readme()
    page = HTML.replace('__CSS__', css).replace('__README__', body).replace('__NAV__', nav).replace('__MILESTONES__', milestones()).replace('__STANDS__', standing()).replace('__PAGES__', pages()).replace('__DATA__', blob)   # before the file is opened: standing() may stop
    with open(out, 'w', encoding='utf-8') as f:
        f.write(dress(page))
    print(f'overview: {len(AREAS)} areas, {len(links)} links, {sum(len(l["L"]) for l in links)} statements '
          f'({sum(1 for l in links for x in l["L"] if x["open"])} open); {sum(count.values())} statements in the areas, '
          f'{sum(edges.values())} dependency edges between them; wrote {os.path.relpath(out, ROOT)} ({os.path.getsize(out) // 1024} KB)')


HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Overview</title>
__CSS__
<style>
.ln{stroke:var(--edge);stroke-width:2;fill:none;cursor:pointer} .ln:hover,.ln.on{stroke:var(--accent);stroke-width:3.5}
.lt{fill:var(--muted);font:11px var(--sans);pointer-events:none} .lbg{fill:var(--bg);opacity:.9}
.nd{cursor:pointer} .nd rect{fill:var(--panel);stroke:var(--line);stroke-width:1.4} .nd:hover rect{stroke:var(--accent);stroke-width:2.4}
.nd text{fill:var(--ink);font:600 13px var(--sans)} .nd text.s{fill:var(--muted);font:11px var(--sans)}
.hb ellipse{fill:var(--photon-bg);stroke:var(--photon);stroke-width:1.8} .hb text{fill:var(--ink);font:600 13px var(--sans)} .hb text.s{font:12px var(--mono);font-weight:400}
.zt rect{stroke:var(--hi);stroke-width:2}
#tip{position:fixed;z-index:20;display:none;max-width:440px;background:var(--panel);border:1px solid var(--line);border-radius:8px;
  padding:8px 10px;font-size:13px;box-shadow:0 6px 24px rgba(0,0,0,.18);pointer-events:none}
code{font-family:var(--mono);font-size:12px} .ok{color:#2f7d4f} .bad{color:var(--hi)}
#links td,#links th,#mx td,#mx th{text-align:left;vertical-align:top}
h3{font-size:16px;font-weight:650;margin:26px 0 8px} p.pr{max-width:900px;margin:0 0 10px;color:var(--muted)}
.tblw{overflow-x:auto;border:1px solid var(--line);border-radius:12px;background:var(--panel);margin:0 0 12px}
table.stands{border-collapse:collapse;width:100%;font-size:14px} table.stands th,table.stands td{text-align:left;vertical-align:top;padding:8px 12px;border-top:1px solid var(--line)}
table.stands tr:first-child th{border-top:0;font-size:12.5px;color:var(--muted);font-weight:600} table.stands td:first-child{width:50%} table.stands td:nth-child(2){width:33%} table.stands code{overflow-wrap:anywhere}
.pgs{display:grid;grid-template-columns:repeat(auto-fill,minmax(330px,1fr));gap:10px;margin:0 0 8px}
a.pg{display:block;color:var(--ink);background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:11px 14px 12px;text-decoration:none} a.pg:hover,a.pg:focus-visible{border-color:var(--accent);text-decoration:none}
a.pg b{font-weight:600} a.pg .vk{display:inline-block;margin-left:8px;padding:0 7px;border-radius:999px;font-size:11.5px;font-weight:600;line-height:18px;vertical-align:1px} a.pg .ln2{display:block;margin-top:4px;font-size:13.5px;line-height:1.45;color:var(--muted)} a.pg .ln2 b{color:var(--ink)}
.ms{max-width:940px;margin:0 0 12px;padding-left:24px} .ms>li{margin:0 0 12px} .ms ul{margin:6px 0 0;padding-left:18px} .ms ul li{margin:0 0 5px}
.ms code{overflow-wrap:anywhere}
details.more{border:1px solid var(--line);border-radius:12px;background:var(--panel);padding:10px 14px} details.more>summary{cursor:pointer;font-weight:600}
.lead{font-size:18px;max-width:900px;margin:0 0 6px;color:var(--muted)}
.rd{margin:34px 0;max-width:1100px} .rd h2{font-size:22px;font-weight:650;margin:0 0 12px;padding-bottom:6px;border-bottom:1px solid var(--line)} .rd h3{font-size:17px} .rd>p{max-width:900px;margin:0 0 12px} .rd>.ms{max-width:900px}
section,h3[id]{scroll-margin-top:56px}
.rd code{font-size:13px} .rd code.s{white-space:nowrap}
.rd pre{max-width:900px;overflow-x:auto;background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:12px 14px;font:13px/1.5 var(--mono)}
.rd table.stands td{line-height:1.5} table.stands.c2 td:first-child{width:34%} table.stands.c2 td:nth-child(2){width:auto}
table.stands.lettered td:first-child{width:34px} table.stands.lettered td:nth-child(2){width:50%} table.stands.lettered td:nth-child(3){width:24%}
.flow{overflow-x:auto;margin:0 0 14px;padding:14px;border:1px solid var(--line);border-radius:12px;background:var(--panel)} .flow svg{min-width:900px}
.flow path{fill:none;stroke:var(--muted);stroke-width:1.4} .flow path.e2{stroke:var(--ink);stroke-width:2.8} .flow path.e3{stroke-dasharray:4 4} .flow marker path{fill:var(--muted);stroke:none}
.flow text{font:13px var(--sans);fill:var(--ink)} .flow text.h{font-size:11.5px;font-weight:650} .flow .tg{fill:var(--panel);stroke:var(--ink);stroke-width:1.2} .flow text.tt{font-size:12px;font-weight:650;text-anchor:middle}
.flow g rect{stroke-width:1.3} .b-input rect{fill:rgba(74,111,165,.12);stroke:#4a6fa5} .b-nt rect{fill:rgba(46,125,50,.12);stroke:#2e7d32} .b-ph rect{fill:rgba(178,106,0,.12);stroke:#b26a00} .b-open rect{fill:rgba(198,40,40,.08);stroke:#c62828;stroke-dasharray:5 4}
@media (max-width:700px){.pgs{grid-template-columns:minmax(0,1fr)}main table.stands,main table.stands tbody,main table.stands tr,main table.stands td{display:block;width:auto!important}main table.stands tr:first-child{display:none}
  main table.stands tr{padding:10px 12px;border-top:1px solid var(--line)}main table.stands tr:nth-child(2){border-top:0}main table.stands td{border:0;padding:2px 0;white-space:normal!important}main table.stands td:nth-child(2){color:var(--muted)}}
</style>
</head>
<body>
<header>
  <h1>Overview</h1>
  <nav class="sec">__NAV__<a href="#have">What we have</a><a href="#pages">Every page</a><a href="#new">Newest</a><a href="#stands">Where it stands</a><a href="#milestones">Milestones</a><a href="#asked">What the film asked</a><a href="#map">The map</a><a href="#links-sec">Every link</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="notebook.html">Notebook</a><a href="torus.html">Holes, tori and ζ</a><a href="physics.html">The physics</a><a href="shtuka.html">Shtuka</a><a href="codes.html">Codes</a><a href="kerr.html">Kerr</a><a href="loops.html">Loops</a><a href="zeros.html">Zeros</a><a href="routes.html">Routes</a><a href="graph.html#/live">Statement graph</a></nav></details>
</header>
<div id="tip"></div>
<main>
__README__

<section id="have"><h2>What we have</h2>
<div class="card"><p style="margin:0"><b>New here? Read <a href="story.html">the whole story</a> first.</b> It is one page with one dial on it. Then the <a href="thesis4.html">nine questions</a>, in order. This page is the library: the same account with its theorems, and everything behind it.</p></div>
<h3>One equation</h3><p class="pr">At a prime <code>q</code> take <code>X² − λX + q = 0</code>. Everything turns on whether it has real roots. When <code>λ² ≤ 4q</code> its two roots have the same size, <code>√q</code>, and that one inequality is Ramanujan's bound for a network, Hasse's bound for an elliptic curve, a zero on the line <code>Re s = ½</code>, and a hole that does not have two horizons. Each of these readings is a theorem (<a href="../../docs/record/the-step.md">the step</a>). They show one algebra under several subjects. They do not say that a lattice is a black hole.</p><p class="pr">There is also one step at each prime. It sends a lattice to its neighbours, or a curve to the curves next to it. One state is left alone by every step, the one that is the same everywhere. All the others shrink, and the question is always how fast. For networks of curves the answer is Ramanujan's bound. For the forces it is the mass gap. For the zeta function it is the Riemann hypothesis.</p><h3>Numbers</h3><ul class="ms"><li><b>The zeros of <code>ζ</code> are the tones of a surface.</b> Send a wave into the space of two-dimensional lattices and listen to it die away: its tones are exactly the zeros of <code>ζ</code>, halved (<code>RH.WaveSystem.surface_isEigen_iff_zeta</code>). Lax and Phillips' theorem, here in Lean. The Riemann hypothesis says that they all fade at one rate, and it is proved. <a href="surfacewave.html">Hear it</a></li><li><b>The primes and the zeros on one space.</b> The integers make a flow whose closed loops are the primes, each of length <code>log p</code>. One length on its space is two sums, one over the zeros and one over the primes (<code>RH.MeetIntegers.one_space_both</code>). <a href="themap.html">See it</a></li><li><b>The networks of supersingular curves are solved at every prime level</b>: Ramanujan's bound (<code>RH.PastExtremal.every_level_root</code>), how they spread (<code>RH.PastExtremal.EntryMult.serreMoments_supersingular</code>), and at 167 a match, one to one, between fourteen patterns on fifteen curves and fourteen modular forms, at every other prime at once (<code>RH.JL167.jl167_joint</code>). <a href="jl167.html">Play them</a></li><li><b>A network can be counted without looking at it.</b> The steps that bring a curve back to itself are a sum of class numbers: Eichler's trace formula, at every prime level from 5 on (<code>RH.EichlerTrace.eichler_trace_formula</code>).</li><li><b>The sign that hides twin primes is the parity of a rank.</b> <code>μ(n) μ(n + 2)</code> is the product of the local signs of one elliptic curve, <code>y² = x(x − n)(x + 2)</code> (<code>RH.FreyChain.twin_parity_nodes</code>), whose <code>L</code>-function has sign <code>(−1)^rank</code> (<code>RH.FreyChain.twinFrey_sign</code>).</li><li><b>Old questions closed on the new proofs</b>: every squarefree <code>n ≡ 5, 6, 7 mod 8</code> is a congruent number (<code>RH.CongruentNumber.isCongruent_of_mod_eight</code>); abc over every imaginary quadratic field by a second proof (<code>RH.NumberFieldAbc.relativeAbc_imagQuadratic_201</code>); Ogg's theorem on the Monster's primes (<code>RH.OggTheorem.ogg</code>); infinitely many even waves on the modular surface, Selberg's theorem (<code>RH.WaveSystem.TrackL4.even_cusp_count</code>).</li></ul><p class="pr"><b>What it stands on, proved by others</b>: the Riemann hypothesis and its generalisations (<code>RH.riemann_hypothesis</code>, <code>RH.generalized_riemann_hypothesis</code>, <code>RH.AlpogePortErh.erh</code>); Birch and Swinnerton-Dyer, the rank for every elliptic curve over ℚ (<code>RH.DensityFunctional.weakBSD_rat</code>) and the leading coefficient; abc, Beal and Fermat; the Weil conjectures in every dimension; Ramanujan's bound and the Galois representations for GL(n); Schanuel's conjecture; the densest packings in dimensions 8 and 24; the existence of Yang–Mills theory on ℝ⁴; the breakdown of Navier–Stokes; the failure of cosmic censorship. By OpenAI, Levent Alpöge, AxiomMath, constantterm/gln, grh-compact, Math Inc and Anthropic. Most are compiled here; for the rest the statement is copied word for word and <a href="../../docs/record/standing.md#proved-conditional-and-to-be-compiled">the build is deferred</a>.</p><h3>Gravity</h3><ul class="ms"><li><b>There was no choice about the law.</b> Ask that it turn with the frame as special relativity says, and that it read the curvature. Then it is Einstein's (<code>RH.FromSymmetry.natural_einstein</code>, <code>natural_empty</code>).</li><li><b>At one point of space, gravity is quantum number theory.</b> Near a singularity a universe moves like a ball on a billiard table, and the table is the space of lattices. From Einstein's equations to the complete set of its quantum waves is one theorem of 45 clauses, with no hypothesis (<code>RH.GravityLaw.Root.RootI</code>).</li><li><b>On a circle of points, Einstein's equations come out of a quantum lattice.</b> As Planck's constant goes to zero, the lattice follows every Gowdy universe that stays inside the table, and whatever it follows obeys Einstein's equations for the two gravitational waves (<code>RH.GravityLaw.EinsteinLimit.rootIIJoint</code>). Ask that the states carry no spare energy and no net momentum, and they follow all of the vacuum universes and nothing else (<code>RH.GravityLaw.EinsteinLimit.rootIIVacuum</code>). The same holds for universes that cross the table's walls (<code>RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded</code>).</li><li><b>Ask nothing of the states, and light appears.</b> What the lattice follows is then exactly Einstein's equations with light as the source (<code>RH.RipplesLight.rootII_light</code>). <a href="universelight.html">Close the ring</a></li><li><b>Black holes</b>: the Kerr metric solves Einstein's equations (<code>RH.GravityLaw.KerrVacuum.kerr_isVacuum</code>), Hawking's radiation follows from it with nothing assumed (<code>RH.GravityLaw.Bogoliubov.hawking_metric</code>), and the last light of a body falling in tells the hole's mass and spin (<code>RH.LateHorizon.last_light</code>).</li></ul><h3>The forces</h3><ul class="ms"><li><b>A mass gap on the four-dimensional lattice, the same in every large volume</b>, with its range written out: SU(2) for <code>β ≤ 11/25</code>, SU(3) for <code>β &lt; 9/40</code>, and every SU(N) with <code>N ≥ 4</code> for <code>β &lt; N²/40</code> (<code>RH.PatchWide.uniformGap_wide</code>, <code>RH.CurvatureGap.gap_ranges</code>). <a href="yangmills.html">The page</a></li><li><b>Confinement</b>: Wilson's area law for every SU(N) at <code>β &lt; N²/24</code> (<code>RH.CurvatureGap.wilson_loop_area</code>).</li><li><b>In two dimensions, no range is needed</b>: rotors with three or more components have a gap at every coupling (<code>RH.RotorGap.rotorGap2D</code>).</li></ul><h3>Matter, out of one network</h3><p class="pr">The thesis behind this project says that the world is a crystal, and that in each of its cells sits one small network: the fifteen supersingular curves at the prime 167. Each chapter asks one question. The mathematics in the middle column is proved. That nature is made this way is the thesis's reading of it, and no theorem says so.</p><div class="tblw"><table class="stands"><tr><th>The question</th><th>What is proved</th><th>What it still owes</th></tr><tr><td>4. <a href="thesis4.html">What is space made of?</a></td><td>the golden ratio is in the cell before anyone puts it there: eight dimensions is where a hole spinning equally in every plane is golden (<code>RH.ThesisCh4.Substrate.golden_extremality_iff</code>)</td><td>one law of motion for cell and network</td></tr><tr><td>5. <a href="chapter5.html">Why does anything move?</a></td><td>things move because neighbours differ; of the fifteen notes one is still and two are golden, and that law has a square root of Dirac's kind (<code>RH.ThesisCh5.Triple.brandt_dirac_sq_vertex</code>)</td><td>the way from that root to the electron</td></tr><tr><td>6. <a href="thesis6.html">Why 137?</a></td><td><code>α⁻¹ = 137.0359991494…</code>, derived from the network and matter’s sea on the 240 roots of <code>E₈</code> (<code>RH.OneLagrangian.light_between</code>)</td><td>why matter goes by the roots</td></tr><tr><td>7. <a href="chapter7.html">What makes things heavy?</a></td><td>only light comes back exactly as it was (<code>RH.ThesisCh7.Spectral.kernel_is_photon</code>); round trips number <code>34 × 54 = 1836</code> (<code>RH.ThesisCh7.proton_backbone</code>)</td><td>a rule that gives each particle its number before looking</td></tr><tr><td>8. <a href="chapter8.html">Why these forces?</a></td><td>hold one octonion unit still and what is left is SU(3) (<code>RH.ThesisCh8.Sept.stab_eq_su3</code>); <code>E₈</code> holds one family of matter three times (<code>RH.ThesisCh8.gen16_roots</code>)</td><td>the map between its two copies of colour</td></tr><tr><td>9. <a href="thesis9.html">The strong force</a></td><td>the exact floor under the gaps of all the networks, and the black hole that has the same one</td><td>the gap at weak coupling</td></tr><tr><td>10. <a href="chapter10.html">Where does the line on the mug come from?</a></td><td>a hop between twelve neighbours is Dirac's equation (<code>RH.ThesisDirac.hop_is_dirac</code>); round trips give Maxwell's energy; the crystal hides itself (<code>RH.ThesisCh10.Continuum.symbol_rate</code>)</td><td>the masses, the weak force, the Higgs field's own piece</td></tr><tr><td>11. <a href="thesis11.html">What happens when somebody looks?</a></td><td>a measurement made of Frobenius, and a golden qubit</td><td>which outcome is found</td></tr><tr><td>12. <a href="thesis12.html">What is gravity?</a></td><td>the cell is soft to a twist and stiff to a squeeze, by a power of <code>φ</code> (<code>RH.ThesisCh12.Stiffness.rung_stiffness</code>); a universe that turns back (<code>RH.ThesisCh12.Bounce.bianchi_threshold</code>)</td><td>the push that turns it, got from the network</td></tr></table></div><h3>What is open</h3><ol class="ms"><li><b>The mass gap at weak coupling</b>, and with it the continuum, which is what the Millennium problem asks for. It comes down to one inequality on one box (<code>RH.OneBox.SmallBox</code>).</li><li><b>Quantum gravity with no symmetry</b>, and the circle at a fixed Planck's constant.</li><li><b>One object over all the primes at every rank</b>, a shtuka over ℚ. Ranks 2, 4 and 8 are done. Rank 16 waits on Lehmer's question whether <code>τ(n)</code> is ever zero, and on nothing else.</li><li><b>Why this network.</b> The thesis derives <code>α</code> from its table. It does not yet derive a mass.</li></ol><p class="pr"><a href="../../docs/record/open.md">Every open statement, by its Lean name</a></p>
</section>

<section id="pages"><h2>Every page</h2>
<p class="pr"><b>Current</b> pages say what the tree proves today. <b>Pictures</b> are computed from definitions. A <b>record</b> is dated, and says at its top what has changed since.</p>
__PAGES__
</section>

<section id="new"><h2>Newest: 30 December to 1 January</h2>
<div class="card">
  <p style="margin-top:0"><b>Closed in those three days.</b> The first, with pictures, is on <a href="dec30.html">the page for 30 December</a>; the day before is on <a href="dec29.html">the page for 29 December</a>.</p>
  <ul>
    <li><b>Fifteen curves and fourteen modular forms have the same tones, at every prime.</b> Fourteen patterns on the supersingular curves at 167 keep their shape under the steps of all primes, and each of them is one modular form of level 167, with the same number at every prime but 167 (<code>RH.JL167.jl167_joint</code>, <code>jl167_every_prime</code>, no hypothesis). Agreement at one prime does not say who is whose; the proof does. <a href="jl167.html">Paint the curves and take a step.</a></li>
    <li><b>The links of that network ring too.</b> Thirteen patterns live on the links alone, and no curve can hear them: six currents and seven tensions (<code>RH.EdgeModes.net167_split</code>, no hypothesis). The new forms of level 334 are thirteen as well, with the same signs. That they are the same thing, one by one, is not proved. The links of every supersingular network split in the same way (<code>split_every_level</code>). <a href="jl167.html#link-s">Watch the currents run.</a></li>
    <li><b>Deep RH, a proof with one cited input.</b> Beyond the Riemann hypothesis lies the convergence of the Euler products on the critical line itself. It is proved for every character but the trivial one from Conrad's condition, <code>ψ₀(x, χ) = o(√x log x)</code> (<code>RH.DeepLine.CharJoin.deepRHChar_iff</code>). One point of the line decides all the others (<code>RH.DeepLine.DeepEquiv.sharpEuler_iff_psiLittleO_primitive</code>), and the condition itself holds for almost every <code>x</code> (<code>RH.DeepLine.AlmostDeep.deepRH_almost_every_primitive</code>). <a href="primongas.html#line-s">In the gas’s words.</a></li>
    <li><b>One space for the primes and the zeros.</b> The line of the integers moves by a unitary flow whose eigenvalues are exactly the zeros of <code>ζ</code>, and one length on its space is two sums: over the zeros, and over the returns of the line to the primes (<code>RH.MeetIntegers.one_space_both</code>). Built with the proved Riemann hypothesis. <a href="themap.html">The page.</a></li>
    <li><b>Root II with light.</b> Ask nothing of the states but bounded energy. What the quantum lattice then follows inside the table is exactly the metrics that solve Einstein's equations with streams of light as the source: the light carries the momentum that the metric's waves lack (<code>RH.RipplesLight.rootII_light</code>, no hypothesis). <a href="universelight.html">Close the ring.</a></li>
    <li><b>Every zero of <code>ζ</code> from one short step.</b> Walk along the primes in steps too short to reach one, and count what you land on after exactly <code>n</code> steps. Those counts hold every zero (<code>RH.ShortCounts.short_counts</code>, no hypothesis; the statement is OpenAI's, for its curve). <a href="shortsteps.html">Walk, and hear the first one.</a></li>
    <li><b>Time fixes heat.</b> A system in balance with its own motion is in the thermal state and no other. Gravity's quantum lattice has one at every temperature, and the gas of the primes only below 1, where its sum is <code>ζ</code> (<code>RH.ThermalFlow.kms_iff</code>, <code>gravity_kms</code>, <code>primes_kms</code>, no hypothesis).</li>
    <li><b>Every tone of a network is a universe.</b> The rule by which Boyle and Turok's universe grows is the characteristic polynomial of one step along a network. So each tone of the 167 network, and of every network of the step at 2 at an odd prime level, is a universe: every one but the even tone never turns back, which is Ramanujan's bound, and the even tone collapses again (<code>RH.Propagator.modes_are_twisted_universes</code>, <code>photon_recollapses</code>, no hypothesis). <a href="jl167.html#uni-s">Play them.</a></li>
    <li><b>Every Dirichlet <code>L</code>-function has its zeros as the notes of a flow</b>, and a mirror pairs the flow of <code>χ</code> with that of <code>χ̄</code> (<code>RH.MeetIntegers.DirichletZeros.eigen_iff</code>, <code>conjc_eigen</code>).</li>
    <li><b>The primes and the zeros weigh the same.</b> Shape a bump and weigh it: two poles, less the primes, less the place at infinity. What is left is never negative, because it is a sum of squares over the zeros of <code>ζ</code> (<code>RH.MeetIntegers.one_space_both</code>). <a href="balance.html">Try to tip it.</a></li>
    <li><b>Big numbers stir fast.</b> Drop paint on one of the fifteen curves at 167. One step at 60 reaches them all, and no tone but the even one is louder than the number of divisors times a square root (<code>RH.ThesisCh9Sept.CompositeBound.composite_bounds</code>, no hypothesis). <a href="stir.html">Stir.</a></li>
    <li><b><code>α⁻¹</code> is the one that got away.</b> The network's equation has sixteen roots. Fifteen are shut in the gaps between its tones, however hard you pull, and the sixteenth stands at 137.03186…; with matter's last term, at 137.0359991494…, the strength of light (<code>RH.ThesisCh6.InterlaceAlpha.alpha_interlace</code>, <code>RH.OneLagrangian.light_between</code>). <a href="runaway.html">Pull on the cage.</a></li>
    <li><b>Could gravity have been different?</b> Turn your head, and 320 dials become two; look across, and Einstein's law is what is left (<code>RH.FromSymmetry.natural_einstein</code>, <code>RH.CascadeBoxes.only_four_all</code>, no hypothesis). <a href="einsteinlaw.html">Read it, and turn the dials.</a></li>
    <li><b>Why does time only go one way?</b> Two cups of milk that look the same, until you turn every drop round: one goes home, and the other cannot (<code>RH.Friction.fold_no_arrow</code>, <code>RH.Friction.hops_settle</code>, no hypothesis). <a href="timearrow.html">Read it, and unstir one.</a></li>
    <li><b>How can you count a walk without walking it?</b> Race a walker who tries every road against somebody in a chair with a table of class numbers: they always agree, at every prime from 5 on (<code>RH.EichlerTrace.brandt_trace</code>, no hypothesis). <a href="twocounts.html">Race them, and type a prime of twelve digits.</a></li>
    <li><b>Why do quarks have a third of a charge?</b> Set a lock of four sheets and see which particle opens, try to build a coloured thing with a whole charge, and squash three families to a coin (<code>RH.FourColours.matter_glue</code>, <code>RH.FourColours.charge_forced</code>, <code>RH.FourColours.up_quarks</code>, no hypothesis). <a href="thirds.html">Try the lock.</a></li>
    <li><b>What does a closed universe sound like?</b> Flash a lamp in a space that closes on itself, look for a lone charge, play its notes, and strike them all at once: they are a prime (<code>RH.ClosedSums.no_lone_source</code>, <code>RH.SphereWaves.spin_count_freq</code>, <code>RH.SphereWaves.pole_is_arrival</code>, no hypothesis). <a href="roundspace.html">Read it, and listen.</a></li>
    <li><b>How do you get through a wall?</b> Send a wave at a wall and count what comes out, turn one small table through its edge, watch a universe fall back, and hunt the primes for a flat one (<code>RH.Barrier.barrier_amplitude</code>, <code>RH.DeltaUniverse.lehmer_iff_never_flat</code>, no hypothesis). <a href="tunnel.html">Read it, and send a wave.</a></li>
    <li><b>Does nature flip coins?</b> Two coins, one tossed and one made of whole numbers. The second remembers, and pays every flip it owes (<code>RH.CoinDoor.rh_iff_coin_pays</code>, <code>RH.CoinPays.coin_pays</code>, no hypothesis). <a href="coin.html">Guess which is which.</a></li>
    <li><b>What is space made of?</b> The thesis's chapter 4 as one story, in six steps: spin a cell, stack it, squeeze it, fold it, count it, strip it. The golden ratio was not put in, and it turns up at nearly every one (<code>RH.ThesisCh4.Substrate.golden_extremality_iff</code>, <code>RH.ThesisCh4.RootGraph.other_block_neighbours</code>). <a href="thesis4.html">Read it, and move everything.</a></li>
    <li><b>Every <code>L</code>-function on one turntable.</b> At each level one flow has two handles, a clock and a ring of numbers, and the turnings it allows are exactly the zeros of all the functions of that level (<code>RH.MeetIntegers.LevelSpace.joint_eigen_iff</code>). <a href="turntable.html">Turn it.</a></li>
    <li><b>Why does anything move?</b> The thesis's chapter 5 as one story: lift a curve and watch the wave walk, hear its notes, find the golden two, grow the net, and stop it when it is flat (<code>RH.ThesisCh5.Triple.brandt_dstar_mul_incid</code>, <code>RH.ThesisCh5.photon_first_every_level</code>). <a href="chapter5.html">Read it, and let go.</a></li>
    <li><b>Why 137?</b> The thesis's chapter 6 as one story: count the ways home, let the number hear itself, light eight lamps. <code>α⁻¹ = 137.0359991494…</code> comes out of one table of fifteen rows and the 240 roots of <code>E₈</code> (<code>RH.OneLagrangian.light_between</code>); why matter goes by the roots is open. <a href="thesis6.html">Read it, and ask the number yourself.</a></li>
    <li><b>What makes things heavy?</b> The thesis's chapter 7 as one story: watch light stand still, walk past a door, climb a golden ladder, count round trips, and test for luck (<code>RH.ThesisCh7.Spectral.kernel_is_photon</code>, <code>RH.ThesisCh7.GoldenDet.lepton_dets</code>). <a href="chapter7.html">Read it, and try.</a></li>
    <li><b>Why these forces?</b> The thesis's chapter 8 as one story: turn a stack of balls, multiply on seven points, hold one direction still, and find one family of matter three times (<code>RH.ThesisCh8.Sept.stab_eq_su3</code>, <code>RH.ThesisCh8.one_generation</code>). <a href="chapter8.html">Read it, and turn it.</a></li>
    <li><b>How strong is strong?</b> The thesis's chapter 9 as one story: let an electron's hand run ahead, count 891 pictures, pull two quarks apart, shake two worlds alike, and drop a black hole into a hot box (<code>RH.CurvatureGap.wilson_loop_area</code>, <code>RH.ThesisCh9.floor_is_window</code>). <a href="chapter9.html">Read it, and pull.</a></li>
    <li><b>Where does the line on the mug come from?</b> The thesis's chapter 10 as one story: race five waves against light, drop a stone on a crystal, spin every dial, pluck a road, and ring fifteen tones (<code>RH.ThesisCh10.Continuum.symbol_rate</code>, <code>RH.ThesisDirac.rest_is_zeta</code>). <a href="chapter10.html">Read it, and pluck.</a></li>
    <li><b>What happens when you look?</b> The thesis's chapter 11 as one story: ask a golden bit, send it witnesses, swap the twins, play Bell's game, and add up every walk (<code>RH.OneConstant.record_is_readout</code>, <code>RH.ThesisCh11.Bell.chsh_golden</code>). <a href="chapter11.html">Read it, and ask.</a></li>
    <li><b>What is gravity?</b> The thesis's chapter 12 as one story: twist a cell and squeeze it, look at time in a mirror, turn up the coupling, and run a universe back to where it turns (<code>RH.ThesisCh12.Stiffness.rung_stiffness</code>, <code>RH.ThesisCh12.Bounce.bianchi_threshold</code>). <a href="thesis12.html">Read it, and push.</a></li>
    <li><b>Two universes, one past.</b> Flat space, and a space with a gravitational wave on its way, are the same in everything one observer has ever seen, and both solve Einstein's equations everywhere. Then the wave arrives (<code>RH.CascadeBoxes.one_observer</code>, no hypothesis). <a href="onepast.html">Bet which one you are in.</a></li>
    <li><b>What a bounce does to the primes.</b> Near its singularity a closed universe is two whole numbers at each epoch, and an elliptic curve. A bounce moves the curve's bad primes by an exact rule, and its Euler factor is known at all of them, 2 included (<code>RH.SpinningTop.bounce_moves_holes</code>, <code>era_end_moves_holes</code>, no hypothesis).</li>
    <li><b>A black hole's last light is the whole hole.</b> A lamp that falls in is seen slower and slower, going round with the horizon. Those two rates are one complex number, and it gives back the mass and the spin (<code>RH.LateHorizon.last_light</code>, <code>hole_from_light</code>, no hypothesis). <a href="lastlight.html">Drop a lamp.</a></li>
    <li><b>Empty space can add up to light.</b> Gravitational waves, each an exact solution for empty space, made quicker and lower without end, converge to a space with a beam of light in it, and the light has the energy of the ripples (<code>RH.ExactRipple.ripples_become_light</code>, no hypothesis; the example is OpenAI's). The quantum lattice has such ripples of its own: states with any energy, on a universe where every field sees nothing move, and the energy fades exactly as light's does (<code>RH.GravityLaw.EinsteinLimit.ripples_exist</code>, no hypothesis). <a href="universelight.html#rip-s">Watch a ring of dust close.</a></li>
    <li><b>Superpositions of universes are mixtures.</b> States that follow different universes become orthogonal as <code>ħ → 0</code>, and a superposition shows only the weights <code>|a|²</code>, never the phases (<code>RH.UniverseMix.superposition</code>, <code>rootII_mix</code>, no hypothesis). And every mixture that the lattice can follow is made of solutions, each by itself (<code>RH.GravityLaw.MixConverse.rootII_mixtures</code>). Which universe is found is not said. <a href="universelight.html#sup-s">Add two.</a></li>
    <li><b>Why gravity adds up the covers.</b> A torus can pass to <code>p + 1</code> larger ones in the time <code>log p</code>. Gravity does not know how its torus is labelled, and a rule that does not know must weigh them alike: that is Hecke's operator (<code>RH.LatticeWork.gravity_forces_hecke</code>). <a href="relabel.html">Change the labels yourself.</a></li>
    <li><b>A prime is a plaquette of SU(2).</b> Time round the prime is area, with string tension <code>½ log q</code> for each half unit of spin and no coupling matched (<code>RH.PrimePlaquette.returns_are_area</code>, <code>exact_tension</code>). Two dimensions only. <a href="plaquette.html">Try it with random turns.</a></li>
    <li><b>Two tops, and one decides for the other.</b> Couple two round tops spin to spin, and after a quarter period the second has turned one way if the first is upright and the other way if it is upside down, two outcomes a half-turn apart. On two quantum spins the same coupling is the controlled gate of a circuit. At a real temperature the same coupling is Lee and Yang's two-spin magnet (<code>RH.SpinningTop.Qubit.coupled_controlled_halfTurn</code>, <code>coupled_leeYang</code>, no hypothesis). Put a racket in place of the first, and each of its flips reverses the push (<code>flip_reverses_coupling</code>). Give a racket a partner that spins fast enough, and it stays by its middle axis for all time (<code>racket_in_field_stable</code>). <a href="racket.html#gate-s">Couple them</a>, or <a href="racket.html#whole-s">watch a racket land on exact fractions.</a></li>
    <li><b>Every symmetric power of a universe's wave is one wave</b> on <code>GL<sub>m+1</sub></code>, for every odd wave of the billiard, and so is the product of two different ones, on constantterm/gln's theorems (<code>RH.WavePowers.wave_powers</code>, <code>wave_products</code>).</li>
    <li><b>Every symmetric power of an elliptic curve over a number field has its zeros on the line</b>, on constantterm/gln's theorems (<code>RH.GLnHasseWeil.curve_symPow_zeros</code>).</li>
    <li><b>Universes may cross the walls: Root II, both halves.</b> The walls of the modular table are marks of the labels, and gravity has one set of labels for all of space. The quantum lattice whose points are relabelled together follows every periodic Gowdy vacuum metric across them, as long as no relabelling leaves the whole universe as it is at any time, by states of bounded energy. And what such states follow solves Einstein's equations for its two waves, whatever walls it crosses, if no open piece of space and time lies on them (<code>RH.GravityLaw.UnfoldedOnly.rootIIUnfolded</code>, no hypothesis). With the energy of those waves and no momentum round the circle they follow every vacuum universe and only vacuum universes, all of Einstein’s equations (<code>RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded</code>, no hypothesis). On the walls themselves the equations for the two waves hold too, with no condition (<code>RH.GravityLaw.OnTheWall.rootIIAllWalls</code>). Open here: the momentum constraint for a universe along a wall. <a href="roots.html#root2proved">The page.</a></li>
    <li><b>Root II, with all of Einstein's vacuum equations.</b> As <code>ħ → 0</code> the quantum lattices of tables follow every Gowdy solution in the table, and what they follow solves the equations for its two waves (<code>rootIIJoint</code>). The momentum constraint is a condition on the states: with the energy of the metric's waves and total momentum zero they follow every vacuum metric in the table, and only vacuum metrics (<code>RH.GravityLaw.EinsteinLimit.rootIIVacuum</code>). No hypothesis. <a href="roots.html#root2proved">The page.</a></li>
    <li><b>OpenAI's release of 31 December, joined.</b> Five theorems proved in OpenAI's Lean, stated here word for word. <b>Cosmic censorship fails in vacuum</b>, weak and strong together, on an open set of smooth data (<code>RH.VacuumCollapse.CosmicCensorship.CosmicCensorshipFails</code>). <b>Simon's N-body problem is settled</b>, and OpenAI's proof is compiled here: almost every motion lasts for ever exactly up to five bodies, and six can fly to infinity in less than a second (<code>RH.ShrinkingPair.lasts_iff</code>, <code>six_fly_off</code>, <code>RH.SixBodies.bs1A_to_five</code>, <code>bs1A_fails_from_six</code>, <code>not_bs1A</code>). <b>Navier–Stokes breaks down at every viscosity</b> (<code>RH.FluidBreakdown.breakdown_every_viscosity</code>). <b>Every unitary Hecke <code>L</code>-function has its zeros on the line</b> (<code>RH.HeckeLine.HeckeRiemannHypothesis</code>), and <b>so have the <code>L</code>-functions of every smooth proper variety</b>, bad primes included, right of <code>m/2</code> in degree <code>m</code> (<code>RH.VarietyZeros.variety_zeros</code>). Proved here: their curvature is this tree's, and their collapse is not the failure of a hole spun too fast (<code>RH.VacuumCensorship.k_eq_kretschmann</code>, <code>two_failures</code>). <a href="limits.html">The page, live.</a></li>
    <li><b>The tennis racket, live.</b> A racket thrown about its middle axis always turns over. Its motion is a Frey curve, the axis that flips is the one whose curve crosses itself, and at infinitely many primes Frobenius tells it from the other two. Every bounce of a closed universe near its singularity is the same flip, and the whole row of bounces is Euclid's algorithm (<code>RH.SpinningTop.frobenius_reads_stability</code>, <code>bounce_is_flip</code>, <code>einstein_row</code>). It is a qubit too: its half-turns are the Pauli matrices (<code>RH.SpinningTop.Qubit.pauli_conj_bloch</code>). <a href="racket.html">Throw it.</a></li>
    <li><b>A universe filled with an SU(2) field, live.</b> The radiation of a closed universe is a classical field of Yang and Mills, a ball in a double well, and the ball's equation is Friedmann's own: one universe inside another as its light (<code>RH.GaugeUniverse.every_universe_has_a_field</code>, <code>field_is_universe</code>). The quantum field is not in it. <a href="gaugeuniverse.html">Watch it.</a></li>
    <li><b>Curvature gives the mass gap at strong coupling, for every SU(N).</b> While the curvature of the group beats the pull of the action, each link forgets its neighbours: a gap for <code>β &lt; N²/40</code> with <code>N ≥ 4</code>, Wilson's area law for <code>β &lt; N²/24</code>, no hypothesis (<code>RH.CurvatureGap.gap_ranges</code>, <code>wilson_loop_area</code>). Weak coupling is open. <a href="yangmills.html">The page.</a></li>
    <li><b>The integers as a flow.</b> Its loops are the primes, each of length <code>log p</code>, and the zeros of <code>ζ</code> are the notes that the flow's one open line loses; a leg of the shtuka is one turn of a loop (<code>RH.MeetIntegers.closed_iff</code>, <code>leg_is_one_turn</code>, <code>notes_kill_iff</code>). <a href="integers.html">Meet the integers</a> · <a href="themap.html">the map between two geometries</a>.</li>
    <li><b>Two consequences of the Riemann hypothesis, each with its page.</b> Right of the line the gas of the primes has a limit once one term is removed, and with charges it needs nothing removed (<code>RH.PrimonGas.deepRHZeta</code>, <code>charged_gas</code>; <a href="primongas.html">the primon gas</a>). Weil's form is gapped in every box, and the gap closes as the box grows (<code>RH.WeilGap.weil_gap</code>; <a href="weilgap.html">the Weil form in a box</a>).</li>
    <li><b>The silent primes.</b> The supersingular network has a single node, and no wave, exactly at <code>2, 3, 5, 7, 13</code>, the primes with <code>p − 1</code> dividing 12; the first wave is at 11. They are also the prime Coxeter numbers of the 24 even unimodular lattices of rank 24, and the quaternion orders there have 24, 12, 6, 4 and 2 units, as many as the lattice has blocks (<code>RH.RootTriangle.one_node_tfae</code>, <code>first_wave</code>, <code>niemeier_silent</code>, <code>all_turns</code>). <a href="silent.html">The page, live.</a></li>
    <li><b>Codes below the MRRW bound, with its own page.</b> OpenAI's proof, compiled whole in the tree since 24 December and named nowhere until now: for every <code>0 &lt; δ &lt; ½</code> the rate of binary codes of relative distance <code>δ</code> is strictly below the McEliece–Rodemich–Rumsey–Welch bound of 1977, and for all large <code>n</code> the kissing number is at most <code>2^(0.39661 n)</code>, below Kabatiansky and Levenshtein's exponent (<code>MetricCodes.Johnson.main_binary_theorem</code>, <code>eventually_kissingNumber_lt_published</code>; 5,283 theorems, no <code>sorry</code>). <a href="codebound.html">The page.</a></li>
    <li><b>Carter's constant, with its own page.</b> The fourth constant of a body round a spinning hole is in Lean on the full Kerr metric: from the hole's twistor (Walker and Penrose), a product over its two light directions, and the square of the electron's constant, Dirac's equation separated round the hole. Joined now: it enters the radial motion multiplied by Hecke's quadratic, through the distances to the two horizons at half the Frobenius roots, and the electron's values without spin are the exponents at infinity of the forms of odd weight (<code>RH.CarterHecke.carter_frobenius</code>, <code>electron_values_eq_exponents</code>). <a href="carter.html">The page.</a></li>
    <li><b>The shtuka of the rank-16 lattices stands on accepted and published theorems, with Lehmer the one input left.</b> The walk between E₈ ⊕ E₈ and D₁₆⁺ is Chenevier and Lannes's published Théorème V.2.2, the Ikeda lift of <code>Δ</code> read on lattices: the tree's eigenvalue <code>μ₁₆(p)</code> is theirs term for term. <code>Δ</code>'s Galois representation and Deligne's bound come from constantterm/gln. So all sixteen fields of the picture follow, and Lehmer enters one of them, the phases of <code>Δ</code>, on three residue classes past <code>3.96·10¹⁴</code>; the other fifteen are one theorem with no Lehmer hypothesis (<code>RH.TreeStitch.PictureButPhases.picture_but_phases_of_published</code>) (<code>RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published</code>, <code>mu16_eq_chenevierLannes</code>). <a href="shtuka.html#rank16-s">The page.</a></li>
    <li><b>The tree stitched</b>: 33 modules and about 517 theorems join folders that had never met. Every December folder is now used by another, 17 of the tree's 22 <code>sorry</code>s are tied to proofs, and gln's Deligne and Ramanujan bounds reach the 26 theorems that still assumed them, among them Hohenberg–Kohn for the billiard's waves and Lehmer's spread from a prime to its powers (<code>RH.TreeStitch</code>; the list is <code>dag/plans/2026-12-30_tree_stitch.md</code>).</li>
    <li><b>The continuum of points, proved</b>: at small coupling the circle of tables is a free closed string, and its limit has a Hilbert space, a cyclic vacuum and a unitary evolution, for every wave system with no hypothesis. Root I's inputs are now Lindenstrauss's published theorem alone, and Root II at a fixed ħ is its Gowdy half; with ħ → 0 and the points together Root II is a theorem, <code>rootIIJoint</code>; the limit is one massless field whose one massless wave is the network's light (<code>RH.GravityLaw.FreeString.continuumCore</code>, <code>circleExistence</code>, <code>rootIInputs_iff_area</code>, <code>light_on_tables</code>). <a href="roots.html#continuum">The page.</a></li>
    <li><b>Selberg's theorem, closed</b>: the even cusp forms of the modular surface are infinitely many, at least <code>c T² − C T log T</code> dimensions below <code>T</code>, and even Hecke–Maaß waves exist, with no hypothesis. A smoothing bump that shrinks tends to the identity, so it cannot miss them all (<code>RH.WaveSystem.TrackL4.even_cusp_count</code>, <code>RH.WaveSystem.Bump.even_waves</code>). <a href="surfacewave.html#selberg-s">The page.</a></li>
    <li><b>The tones of the modular surface are exactly the zeros of <code>ζ</code></b>: Lax and Phillips' system of the space of lattices, built from the waves entering and leaving its cusp, has the eigenvalues <code>ρ/2 − ½</code> and no others, so the Riemann hypothesis is that it rings down at one rate (<code>RH.WaveSystem.surface_isEigen_iff_zeta</code>, <code>surface_rh_iff_vertical</code>). The 167 network with Serre's ray as its horn has the same theorem with its echo (<code>RH.WaveSystem.TrackJ2.modularSpectrum_167</code>). Every wave dies by leakage alone, the even cusp part splits into Hecke–Maaß waves, and at every prime level an opened network's bound states are counted by Levinson's formula (<code>RH.WaveSystem.TrackJ1.isEigen_re_neg</code>, <code>RH.WaveSystem.TrackK2.evenWave_of_eigenvalue</code>, <code>RH.WaveSystem.TrackK1.second_bound_state</code>). <a href="surfacewave.html">The page.</a></li>
    <li><b>The parity of twin primes is the parity of a rank.</b> <code>μ(n) μ(n + 2)</code> is the product of the local signs at the nodes of the Frey curve <code>y² = x(x − n)(x + 2)</code>, whose <code>L</code>-function has sign <code>(−1)^rank</code>; the node signs are OpenAI's Atkin–Lehner relation, and the parity input becomes the parity of these ranks (<code>RH.FreyChain.twin_parity_rank</code>, <code>twinParityZ_iff_ranks</code>). Over <code>𝔽_q[t]</code> two-point Chowla holds in degree 2 (<code>RH.TwinPrime.chowla_quadratic</code>). The tree's Frey stitch builds the same curve as the sheet-swap quotient, and its two Fricke signs at the twin level agree (<code>RH.TwinPrime.twinFrey_sheet</code>, <code>two_fricke_signs</code>, <code>RH.FreyChain.chi8_mul_chi8'</code>). <a href="pairhole.html">The page.</a></li>
    <li><b><code>GL_n</code> in Lean, accepted</b>: constantterm/gln passed Andrew Sutherland's comparator, and with it Deligne's bound for every eigenform and Ramanujan's bound and the zeros on the line for the billiard's waves (<code>RH.GLnGalois.deligneBound_of_gln</code>, <code>RH.GLnWaves.ramanujan_of_gln</code>). Strong Birch and Swinnerton-Dyer's source is in the tree, and its order clause holds with no hypothesis (<code>RH.FiveProved.strongBSD_order_clause</code>).</li>
    <li><b>A pair of primes is a black hole</b>, with its horizons on the primes, and every divisor pair of a level is one, their traces adding up to <code>2σ(N)</code> (<code>RH.TwinLink.pair_hole_factor</code>, <code>level_holes_trace</code>). <a href="pairhole.html">The page.</a></li>
    <li><b>One crossing theorem for a spinning hole, a vortex and the gap step</b>: at fixed mass the Myers–Perry hole's free energy is the stretching theorem's pencil, and its count of unstable directions comes from the same engine (<code>RH.HoleStretch.bend_eq_pencil</code>, <code>count_by_crossing</code>).</li>
    <li><b>The twist through a blocking step</b>: bond moving lowers the sector without flux outright, and on the flux sector the step is the twist raising the mean action, proved on the two-dimensional SU(2) torus (<code>RH.TwistJoin.noFluxW_big_le_small</code>, <code>RH.TwistAction2D.twistRatio_mono</code>). <a href="yangmills.html">The page.</a></li>
    <li><b>The walls at every prime level</b>: the supersingular Hecke family's Ihara factors change their winding at <code>σ = 0</code>, <code>½</code> and <code>1</code> and nowhere else, with no hypothesis; opened at one cell, every leaking resonance sits at <code>Re s ≤ ½</code>, on the line exactly for the cusp-form modes, and the modular surface's all lie on <code>Re s = ¼</code> (<code>RH.OpenEnd.WindingEveryLevel.every_level_walls</code>, <code>RH.OpenEnd.CuspForms.every_level_cusp_forms</code>, <code>RH.OpenEnd.ArithmeticEcho.modular_resonance</code>). <a href="chain.html">The page.</a></li>
    <li><b>E₈'s three-fold screw is Eisenstein</b>: <code>(1 − C¹⁰)(1 − C²⁰) = 3</code>, <code>|det(1 − C¹⁰)| = 81</code>, and on the icosians it is <code>x ↦ x(1 + ω)</code> (<code>RH.TwinLink.screw_norm</code>, <code>screw_det</code>, <code>screw_icosian</code>), <a href="icosian.html">the page</a>. The ways between the network's cells carry the matter's stress and a metric light feels (<code>RH.ThesisDirac.load_is_stress</code>, <code>light_loads</code>).</li>
    <li><b>The magic function's slope at the kissing shell is the kissing number</b>: <code>f′(2) = −1/16380</code> from Leech's 196560 contacts, and back (<code>RH.KissingSlope.slope_from_kissing</code>, <code>kissing_from_slope</code>), and on every lattice where the Cohn–Elkies bound is tight the minimal vectors carry all the dilation, E₈ and Leech its instances (<code>RH.KissingSlope.kissing_law</code>). <a href="spherepacking.html">The page.</a></li>
  </ul>
  <p style="margin-bottom:0"><a href="dec29.html">29 December, drawn with its theorems</a> · <a href="tau.html">τ, recomputed in your browser</a> · <a href="notebook.html">every pass, in the notebook</a> · <a href="dec28.html">27 and 28 December</a></p>
</div></section>

<section id="stands"><h2>Where it stands</h2>
<p class="pr">Everything called proved rests on Lean's three standard axioms and nothing else.</p>
__STANDS__
</section>

<section id="milestones"><h2>Milestones</h2>
__MILESTONES__
</section>

<section id="asked"><h2>What the film asked, and what has happened since</h2>
<div class="card">
  <p style="margin-top:0"><a href="film.html">The film</a> tells this project as one story. So many proofs came at once: is there one mechanism under them, and why does it look like physics? Three ideas keep coming back. The places have to balance. A flip swaps two sides, and its mirror is one half. And twist saves from collapse. Its third part, made on 26 December, closes on five open questions.</p>
  <ul>
    <li><b>Is every note of the billiard inside the edge? Yes.</b> Ramanujan's bound for the waves of a universe near its singularity follows from constantterm/gln's Lean proof, accepted on 30 December (<code>RH.GLnWaves.ramanujan_of_gln</code>).</li>
    <li><b>Does the gap survive at the strength of the real world? Open.</b> The proved range has grown, and now covers every SU(N) at strong coupling (<code>RH.CurvatureGap.gap_ranges</code>). <a href="yangmills.html">The page.</a></li>
    <li><b>Can gravity be made quantum at every point of space at once? Along one direction of space, as <code>ħ → 0</code>, yes.</b> A quantum lattice follows Einstein's solutions, and what it follows solves his equations (<code>RH.GravityLaw.EinsteinLimit.rootIIVacuum</code>). With no symmetry, or at a fixed <code>ħ</code>, it is open. <a href="roots.html">The page.</a></li>
    <li><b>What is the law of the steps beyond eight dimensions? At rank 16 it is known, up to Lehmer's question</b>, by Chenevier and Lannes's published theorem (<code>RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published</code>). Beyond that it is open.</li>
    <li><b>Will the claim about fluids stand? The breakdown is proved</b>, by OpenAI in Lean, with no force and at every viscosity (<code>RH.FluidBreakdown.breakdown_every_viscosity</code>). <a href="limits.html">The page.</a></li>
  </ul>
  <p><b>Theorems behind the film's pictures</b>, each with no hypothesis:</p>
  <ul>
    <li><b>Twist saves from collapse.</b> Converging light must focus; give the rays a little rotation in empty space, without shear, and they never meet. A round space under the Ricci flow ends by the same law (<code>RH.PenroseFocusing.penrose_focusing</code>, <code>twist_never_focuses</code>, <code>einstein_flow_is_ray</code>).</li>
    <li><b>The proofs end on one balance.</b> The film says that the big proofs turn at the same place. For three of them it is now a theorem: the flag in Beal, the common quotient in the rank and Frey's lattice in abc are all changes of one arithmetic degree (<code>RH.MeetIntegers.IntegerLegs.flag_arakelov</code>, <code>quot_arakelov</code>, <code>frey_arakelov</code>). The product formula behind the zeros of <code>ζ</code> is a bound by the same degree over every number field (<code>RH.ZerosBalance.Fields.zeros_arakelov_field</code>).</li>
    <li><b>Spin turns heat into time.</b> Light leaving a spinning hole comes back after one period in complex time. At rest it is imaginary, and is the hole's temperature; at full spin it is real, and the hole is cold (<code>RH.HoleComplexTime.kerr_complex_period</code>).</li>
    <li><b>A universe's first light is measured by a hole.</b> How far light runs in one deep era of a closed universe, added up over the ways the universe can come in, is <code>π</code> times how fast a Kerr hole turns over how hot it is (<code>RH.LightTravel.era_average_hole</code>). Its sine transform is the function that counts the same table's quantum notes (<code>mean_light_sine</code>). Why is not known.</li>
    <li><b>From scattering particles to the Leech lattice.</b> Eight particles in the Grassmannian give <code>E₈</code>, and six more always add the same piece; at twenty the Leech lattice appears, with four planes (<code>RH.GrassmannCluster.gr38_typeE8</code>, <code>ladder_step</code>, <code>rung_chi3_leech</code>).</li>
    <li><b>Quaternions count modular forms.</b> Let the Hurwitz quaternions of one norm turn a particle of any spin above zero. The traces add up to 24 times the Hecke eigenvalues at level 2 (<code>RH.EichlerLink.eichler_link</code>).</li>
  </ul>
</div></section>

<section id="map"><h2>How it fits together</h2>
<div class="card">
  <p style="margin-top:0">Every area of the record meets the others at four places. <b>The Hecke quadratic</b> <span class="mono">X² − λX + q</span>:
  a prime's Hecke operator, a black hole's horizon equation, a factor of a code's zeta function, the potential of the M-theory vacuum.
  <b>The rapidity</b> <span class="mono">½ log q</span>: the photon's stretch, the gauge coupling, the touch of a prime's hole, the length of its
  orbit. <b>The table</b> <span class="mono">PGL₂(ℤ)\ℍ</span>: the billiard near a singularity, where the Hecke wave lives and where every hole
  sits as a torus. <b>The inversion</b> <span class="mono">u ↦ u⁻¹</span>: Turok's sheet swap, the exchange of a hole's two horizons, the
  Frobenius swap, the bit of the codes and the twist that makes the Golay code. On the modulus of an elliptic curve it leads to the Frey curve of
  a + b = c, and so to abc and Beal. Hover a link for the Lean statements that make it; click an area to open its page.</p>
  <svg id="map-svg" viewBox="0 0 1000 670"></svg>
  <p class="note" id="mapnote"></p>
</div></section>

<section id="links-sec"><h2>Every link</h2>
<details class="more"><summary>The table of links, each with its Lean statements</summary><div style="overflow-x:auto"><table id="links"></table></div></details></section>

<section id="counts"><details class="more"><summary>How often one area's statements use another's</summary><div style="overflow-x:auto"><p class="note">Dependency edges between the areas' statements, read from
<span class="mono">dag/graph.jsonl</span> (a statement's area is its namespace's). They count how much Lean already joins two areas, the
links above included.</p><table id="mx"></table></div></details></section>
</main>
<script>
const D = __DATA__;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const A = {}; D.areas.forEach(a => A[a.k] = a);
const title = k => A[k] ? A[k].t : D.hubs[k].t;
const st = x => x.open ? '<span class="bad">open</span>' : '<span class="ok">closed in Lean</span>' + (x.since ? ' <span class="muted">(built after the statement graph)</span>' : '');
function box(k) { const [x, y] = D.pos[k]; return {x, y, w: Math.max(k === 'zeta' ? 230 : 180, A[k].t.length * 7.6 + 24), h: k === 'zeta' ? 56 : 52}; }
function draw() {
  let s = '';
  D.links.forEach((l, i) => {
    const [x1, y1] = D.pos[l.a], [x2, y2] = D.pos[l.b], mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
    s += `<path class="ln" data-i="${i}" d="M${x1} ${y1} Q ${mx + (y2 - y1) * 0.08} ${my - (x2 - x1) * 0.08} ${x2} ${y2}"/>`;
  });
  Object.entries(D.hubs).forEach(([k, h]) => { const [x, y] = D.pos[k];
    const c = A[k] ? `<text class="s" text-anchor="middle" x="${x}" y="${y + 30}" style="font:11px var(--sans);fill:var(--muted)">${A[k].c} statements</text>` : '';
    s += `<g class="hb"><ellipse cx="${x}" cy="${y + (A[k] ? 6 : 0)}" rx="100" ry="${A[k] ? 42 : 36}"/><text text-anchor="middle" x="${x}" y="${y - 3}">${esc(h.t)}</text><text class="s" text-anchor="middle" x="${x}" y="${y + 15}">${esc(h.s)}</text>${c}</g>`; });
  D.areas.forEach(a => { if (D.hubs[a.k]) return; const b = box(a.k);
    s += `<g class="nd ${a.k === 'zeta' ? 'zt' : ''}" data-k="${a.k}"><rect x="${b.x - b.w / 2}" y="${b.y - b.h / 2}" width="${b.w}" height="${b.h}" rx="10"/>` +
      `<text text-anchor="middle" x="${b.x}" y="${b.y - 3}">${esc(a.t)}</text><text class="s" text-anchor="middle" x="${b.x}" y="${b.y + 15}">${a.c} statements</text></g>`; });
  D.links.forEach((l, i) => {
    const [x1, y1] = D.pos[l.a], [x2, y2] = D.pos[l.b], mx = x1 + (x2 - x1) * l.t + (y2 - y1) * 0.04, my = y1 + (y2 - y1) * l.t - (x2 - x1) * 0.04;
    const w = l.l.length * 5.6 + 8;
    s += `<rect class="lbg" x="${mx - w / 2}" y="${my - 9}" width="${w}" height="15" rx="4"/><text class="lt" text-anchor="middle" x="${mx}" y="${my + 2}">${esc(l.l)}</text>`;
  });
  $('map-svg').innerHTML = s;
  const tip = $('tip'), show = (e, h) => { tip.innerHTML = h; tip.style.display = 'block'; tip.style.left = Math.min(e.clientX + 14, innerWidth - 460) + 'px'; tip.style.top = (e.clientY + 14) + 'px'; };
  $('map-svg').querySelectorAll('.ln').forEach(p => { const l = D.links[+p.dataset.i];
    p.addEventListener('mousemove', e => show(e, `<b>${esc(title(l.a))} — ${esc(title(l.b))}</b><br>${esc(l.s)}<br>` + l.L.map(x => `<code>${esc(x.n)}</code> ${st(x)}`).join('<br>')));
    p.addEventListener('mouseleave', () => tip.style.display = 'none'); });
  $('map-svg').querySelectorAll('.nd').forEach(g => { const a = A[g.dataset.k];
    g.addEventListener('mousemove', e => show(e, `<b>${esc(a.t)}</b>: ${a.c} statements<br><span class="muted">${esc(a.ns.join(', '))}</span><br>click to open <code>${esc(a.page)}</code>`));
    g.addEventListener('mouseleave', () => tip.style.display = 'none');
    g.addEventListener('click', () => location.href = a.page); });
  const n = D.links.reduce((t, l) => t + l.L.length, 0), o = D.links.reduce((t, l) => t + l.L.filter(x => x.open).length, 0);
  $('mapnote').textContent = `${D.links.length} links resting on ${n} statements, ${n - o} closed in Lean and ${o} open; ` +
    `${D.areas.reduce((t, a) => t + a.c, 0)} of the map's ${D.total} statements fall in these areas.`;
}
function tables() {
  $('links').innerHTML = '<tr><th>between</th><th>what it says</th><th>Lean</th></tr>' + D.links.map(l =>
    `<tr><td>${esc(title(l.a))} — ${esc(title(l.b))}</td><td>${esc(l.s)}</td><td>${l.L.map(x => `<code>${esc(x.n)}</code> ${st(x)}`).join('<br>')}</td></tr>`).join('');
  $('mx').innerHTML = '<tr><th>areas</th><th>edges</th></tr>' + D.edges.map(e => `<tr><td>${esc(title(e.a))} — ${esc(title(e.b))}</td><td class="mono">${e.c}</td></tr>`).join('');
}
draw(); tables();
// a link to a folded part opens it
function unfold() { const e = location.hash.length > 1 && document.getElementById(decodeURIComponent(location.hash.slice(1))); if (!e) return;
  let d = e.closest('details.more'), hit = !!d; while (d) { d.open = true; d = d.parentElement.closest('details.more'); } if (hit) e.scrollIntoView(); }
addEventListener('hashchange', unfold); unfold();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
