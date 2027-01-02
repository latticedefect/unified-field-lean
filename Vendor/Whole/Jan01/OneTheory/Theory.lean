import Physics
import Theorems.Thm_RH_generalized_riemann_hypothesis
import Vendor.Whole.Dec25.CongruentNumbers.SixModEight
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec14.AbcRow.AbcWire
import Vendor.Whole.Dec30.WaveSystem.Bump.Selberg
import Vendor.Whole.Dec30.WaveSystem.TrackL4.Count
import Vendor.Whole.Dec26.PrimesInAP.PrimesInAP
import Vendor.Whole.Dec31.WeilGap.Gap
import Vendor.Whole.Dec24.JensenHyperbolic.Polya
import Vendor.Whole.Dec24.OggTheorem.OggJoins
import Vendor.Whole.Dec24.LehmerClasses.ClassesKolberg
import Vendor.Whole.Jan01.ChowlaAll.Chowla
import Vendor.Whole.Dec24.GravityLaw.HoleCover
import Vendor.Whole.Dec24.GravityLaw.CoverJoins
import Vendor.Whole.Dec27.PastExtremal.Root
import Vendor.Whole.Dec25.PictureJoins.EpochCurve
import Vendor.Whole.Dec31.SpinningTop.HandleKerr
import Vendor.Whole.Dec31.SpinningTop.Primes
import Vendor.Whole.Jan01.DeltaUniverse.Flat
import Vendor.Whole.Dec24.OpenaiLawBridge.Lattice
import Vendor.Whole.Dec25.EichlerLink.Link
import Vendor.Whole.Jan01.LightVortex.TimeCount
import Vendor.Whole.Jan01.CurveSatoTate.Curves
import Vendor.Whole.Jan01.IslandJoins.GoldenEnds
import Vendor.Whole.Jan01.IslandJoins.EchoFactor
import Vendor.Whole.Jan01.Supplied.Supplied
import Vendor.Whole.Dec29.GLnGalois.LatticeParameter
import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec31.DistinctWaves.Waves
import Vendor.Whole.Jan01.BoundedGaps.Gaps
import Vendor.Whole.Jan01.OneTheory.CurveRoot
import Vendor.Whole.Jan01.OneTheory.DeltaRoot
import Vendor.Whole.Jan01.OneTheory.Everywhere
import Vendor.Whole.Dec24.AlpogePortErh.PortErh
import Vendor.Whole.Dec24.AlpogePortTargets.ArtinDedekind
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec19.MordellWeil.RankDoor
import Vendor.Whole.Dec24.PackingJoins.Viazovska
import Vendor.Whole.Dec24.PackingJoins.LeechOptimal
import Vendor.Whole.Dec25.AlpogeP05Bridge.LogMax
import Vendor.Whole.Jan01.TwinFq.Infinite
import Vendor.Whole.Jan01.PrimeTuples.DirAssembly
import Vendor.Whole.Jan01.PrimeTuples.ChebotarevTwisted
import Vendor.Whole.Jan01.DegreeFour.Count
import Vendor.Whole.Jan01.GasCharge.Curve
import Vendor.Whole.Jan01.GasCharge.NumberField
import Vendor.Whole.Jan01.GasCharge.Cyclotomic
import Vendor.Whole.Jan01.GasCharge.Photon
import Vendor.Whole.Jan01.CavityPrimes.Count
import Vendor.Whole.Jan01.NetworkTrees.EveryLevel
import Vendor.Whole.Jan01.VolumeRoot.VolumeRoot
import Vendor.Whole.Jan01.InterferenceStitch.Frobenius
import Vendor.Whole.Jan01.InterferenceStitch.Returns
import Vendor.Whole.Jan01.HoleSheet.Sheet
import Vendor.Whole.Jan01.PlaneSeven.Joins
import Vendor.Whole.Jan01.OneTheory.LocalRH
import Vendor.Whole.Jan02.NightQuantum.RankMirror
import Vendor.Whole.Jan02.SplitPrimes.SplitPrimes
import Vendor.Whole.Jan02.NightLight.WalkLaw
import Vendor.Whole.Jan02.NightLight.TreePole
import Vendor.Whole.Jan02.NightLight.CurveBody
import Vendor.Whole.Jan02.NightLight.HeckeBoost
import Vendor.Whole.Jan02.NightLight.CoverBoost
import Vendor.Whole.Jan02.NightLight.PointsAndTrees
import Vendor.Whole.Jan02.NightLight.FlipRate
import Vendor.Whole.Jan02.NightQuantum.JoinedPair
import Vendor.Whole.Jan02.NightQuantum.PlaceEnergy
import Vendor.Whole.Jan02.FourRungs.One

/-!
# One theory: number theory, physics, and the theorems that make them one

`Physics.lean` put physics on one page. Here it is one of three parts of a single proposition, `Theory`, proved with no hypothesis
(`theory`): the number theory, the physics, and the **bridges**, each a theorem in which an object of one subject is an object of the
other. A fourth part, `Accepted`, holds what follows from accepted Lean that is not compiled here (constantterm/gln, AxiomMath),
as implications from their named statements.

**The picture the bridges draw.** A prime `p` is a return of length `log p`: the closed orbit of the scaling flow, the period of a
collapse that repeats (an echo of length `log p` is summed by the Euler factor of `p`, `echo_prime`), a table of the billiard that folds
onto itself. Its Frobenius is a unit quaternion, an `SU(2)` link: for a curve, the one-link lattice law is what its primes sample
(`curve_wilson`); for the walk on `SU(2)` by the Hurwitz quaternions, the Hecke eigenvalues of level `2` (`walk`). The handle of a
moving body at `p` is the Kerr hole of `p` (`handle_is_kerr`), and Frobenius's sign tells the racket's unstable axis (`racket`). The
billiard's rational epochs are curves whose ranks are orders of vanishing (`epoch_rank`), its covers of degree `p` are Hecke's `T_p`
(`covers_are_hecke`), its tones are the zeros of `ζ` (in `Physics`). Ramanujan's bound at every level and the lattice mass gap are one
spectral condition (`one_condition`); Lehmer's conjecture is that no universe of `Δ` is flat (`lehmer_flat`); four dimensions, as the
shadow of `E₈ ⊕ U`, count the primes (`shadow`); and the Weil form of `ζ` has a mass gap in every box that closes in infinite volume
(`weil_box`). A number field is a gas of the primes, one neutral part and charged ones (`cyclotomic_gas`), whose value at the photon's pole
is the class number formula (`class_number`), and the photon's `+1` is that gas's counterterm (`photon_counterterm`). A prime's density is
the fringe pattern of its returns (`prime_fringes`), and with Frobenius for a clock every state keeps its mean exactly at the Monster primes
(`monster_clock`). The hole Frobenius glues is round in every even dimension (`round_hole`); the corners of the plane's seven colours make
`E₈` (`corners_e8`). The 4D lattice is a strict root at each volume and every coupling (`volume_root`); what is open is one `q` for all
volumes (`volume_not_uniform`, `open_gap_is_root`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTheory

/-- **Number theory**, every line with no hypothesis. -/
structure Numbers : Prop where
  /-- The Riemann hypothesis. -/
  zeros : RiemannHypothesis
  /-- The same for Dirichlet `L`-functions right of the line. -/
  dirichlet : type_of% @RH.generalized_riemann_hypothesis
  /-- Birch and Swinnerton-Dyer, the rank: the order of `L(E, s)` at `1` is the rank of `E(ℚ)`, every curve over `ℚ`. -/
  rank : type_of% @RH.DensityFunctional.order_curveL_eq_finrank
  /-- The sign of the functional equation is `(−1)^rank`. -/
  parity : type_of% @RH.DensityFunctional.sign_eq_neg_one_pow_rank
  /-- Every squarefree `n ≡ 5, 6, 7 mod 8` is congruent. -/
  congruent : type_of% @RH.CongruentNumber.isCongruent_of_mod_eight
  /-- The prime number theorem for the symmetric square of every elliptic curve. -/
  sym_square : type_of% @RH.CurveSatoTate.symSquarePNT
  /-- Birch and Swinnerton-Dyer's product at the centre is Conrad's condition. -/
  centre : type_of% @RH.CurveSatoTate.deepRHCentre_iff_conrad
  /-- abc. -/
  abc : type_of% @RH.AbcRow.conjecture
  /-- Ramanujan's bound at every prime level, weight two. -/
  ramanujan : type_of% @RH.FltInputs.ramanujan_every_level
  /-- Even Hecke–Maaß waves exist, and the even cusp forms grow like `T²` (Selberg). -/
  selberg : type_of% @RH.WaveSystem.Bump.even_waves
  selberg_count : type_of% @RH.WaveSystem.TrackL4.even_cusp_count
  /-- Primes in progressions with square-root error, one constant for every modulus. -/
  progressions : type_of% @RH.PrimesInAP.psiAP_bound_uniform
  /-- Every Jensen polynomial of `Ξ` is hyperbolic. -/
  jensen : type_of% @RH.JensenHyperbolic.jensen_hyperbolic
  /-- Weil's positivity criterion and Li's criterion. -/
  weil_positive : RH.FormalConjectures.FCWeilPositive
  li : RH.FormalConjectures.FCLiPositive
  /-- At every zero of `ξ` the Rankin–Selberg integral of every odd wave vanishes to at least its order. -/
  rankin : RH.GravityLaw.SymSqEntireProof.RankinDivisible
  /-- The golden unit at both ends of the strip: `L′(χ₅, 0) = (√5/2) L(χ₅, 1)`. -/
  golden : type_of% @RH.IslandJoins.golden_ends
  /-- Ogg's theorem. -/
  ogg : type_of% @RH.OggTheorem.ogg
  /-- `τ(p) ≠ 0` below `396156469247999`. -/
  lehmer : type_of% @RH.LehmerClasses.lehmer_lt_396156469247999
  /-- Two-point Chowla over `𝔽_q[t]` in every degree. -/
  chowla : type_of% @RH.ChowlaAll.chowla_two_point.{0}
  /-- The Riemann hypothesis for every number field (Alpöge). -/
  erh : Alpoge.ExtendedRiemannHypothesis.Statement
  /-- Artin's holomorphy conjecture (Alpöge). -/
  artin : Alpoge.ArtinHolomorphy.Statement
  /-- Dedekind's conjecture (Alpöge). -/
  dedekind : Alpoge.DedekindConjecture.Statement
  /-- The Riemann hypothesis for `L(E, s)`, every elliptic curve over `ℚ` (OpenAI). -/
  curve_zeros : type_of% @RH.DensityFunctional.curveL_zero_re_eq_one
  /-- Fermat's Last Theorem (OpenAI's Beal). -/
  fermat : FermatLastTheorem
  /-- Mordell–Weil over every number field (Stoll). -/
  mordell_weil : type_of% @WeierstrassCurve.Affine.fg_point_of_numberField.{0}
  /-- `E₈` is the densest packing in dimension 8 (Viazovska). -/
  packing_eight : type_of% @RH.PackingJoins.spherePackingConstant_eight
  /-- The Leech lattice is the densest in dimension 24 (Cohn–Kumar–Miller–Radchenko–Viazovska). -/
  packing_twentyfour : type_of% @RH.PackingJoins.spherePackingConstant_twentyFour
  /-- abc over every number field, uniformly (Alpöge). -/
  abc_fields : Alpoge.AbcStatement.UniformImpl
  /-- Infinitely many twin primes over every `𝔽_q[t]`, `q ≥ 7`, for every shift. -/
  twin_Fq : type_of% @RH.TwinFq.twinPrimeStatementFq.{0}
  /-- The number of twin prime pairs of degree 4 over `𝔽_q[t]`, `q ≡ 1 (mod 4)`. -/
  twin_degree_four : type_of% @RH.TwinPrime.QuarticNu.degreeFourCount
  /-- The prime k-tuples conjecture over `𝔽_q[t]` for every odd `q`: `nᵐ N = qⁿ + O(q^{n−1/2})`. -/
  tuples_Fq : type_of% @RH.PrimeTuples.prime_tuples_odd
  /-- Chebotarev over `𝔽_{q²}(t)` in Bombieri's twisted form: every twisted Frobenius count is `q² + 1 + O(|G| g q)`. -/
  chebotarev : type_of% @RH.PrimeTuples.chebotarev_twisted.{0, 0}
  /-- The Euler product of every elliptic curve over `ℚ` converges to `L(E, s)` at every `Re s > 1`. -/
  curve_euler : type_of% @RH.GasCharge.curve_euler_right
  /-- The class number formula as the limit of the primes' gas of a number field at `s = 1`. -/
  class_number : type_of% @RH.GasCharge.field_gas_at_one
  /-- `Tr B(64) = 144` at exactly two primes, `167` and `431`. -/
  cavity : type_of% @RH.CavityPrimes.cavity_primes
  /-- At every prime level the mass of the supersingular network divides its spanning trees. -/
  trees : type_of% @RH.NetworkTrees.trees_every_level
  /-- The local Riemann hypothesis for every elliptic curve over `ℚ` at every prime: every zero of `1 − a_p p^{−s} + p·p^{−2s}` is on `Re s = ½`. -/
  curve_local_rh : type_of% @RH.OneTheory.curve_local_rh
  /-- The zeros of `L(E, s)` have a mirror of square `−1` exactly when the rank of `E(ℚ)` is even, every curve over `ℚ`. -/
  rank_mirror : type_of% @RH.NightQuantum.RankMirror.every_curve
  /-- The primes that split completely in a Galois field of degree `n` are `1/n` of all primes, with the error of a square root
  (the identity class of Alpöge's effective Chebotarev). -/
  split_primes : type_of% @RH.SplitPrimes.split_primes
  /-- The prime number theorem of the network at 167: `d π_d = 3^d` up to `(14 + 15d)(2√2)^d`. -/
  network_primes : type_of% @RH.NightLight.WalkLaw.primes_law
  /-- The class number formula of a network: the pole of the product over its prime walks counts its spanning trees. -/
  network_class_number : type_of% @RH.NightLight.TreePole.primes_count_trees

/-- **The bridges**: each line a theorem in which an object of number theory is an object of physics. No hypothesis. -/
structure Bridges : Prop where
  /-- The degree-`p` covers of a Gowdy solution of Einstein's equations are solutions ... -/
  covers : type_of% @RH.GravityLaw.HoleLattice.cover_isGowdySolution
  /-- ... and the sum of a wave over them is Hecke's `T_p`. -/
  covers_are_hecke : type_of% @RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp
  /-- Ramanujan's bound at every level is the band condition of one step ... -/
  one_condition : type_of% @RH.PastExtremal.every_level_root
  /-- ... and so is the lattice mass gap. -/
  one_condition_gap : type_of% @RH.PastExtremal.uniformGap_iff_root
  /-- The one statement, every state above the vacuum is in the band, with four instances: the networks and every elliptic curve
  (proved), the waves (Ramanujan's bound) and the 4D lattice (the mass gap). -/
  four_instances : type_of% @RH.OneTheory.four_instances
  /-- The band is `SU(2)`: a value is in it exactly when it is `2√q` times the real part of a unit quaternion. -/
  band_is_su2 : type_of% @RH.OneTheory.band_iff_link
  /-- Every Frobenius of an elliptic curve is a Kerr hole with no horizon, at every prime. -/
  no_horizon : type_of% @RH.OneTheory.curve_no_horizon
  /-- The vacuum, the one state outside the band, is the Kerr hole with horizons `q/2` and `½`. -/
  vacuum_horizons : type_of% @RH.OneTheory.vacuum_horizons
  /-- The 4D lattice is a strict root in every large volume at strong coupling. -/
  lattice_root : type_of% @RH.OneTheory.lattice_root_strong
  /-- The open gap at every coupling is exactly the last instance of the one statement. -/
  open_gap_is_root : type_of% @RH.OneTheory.open_gap_iff
  /-- The tree's lattice gauge theory is OpenAI's, whose continuum is Yang–Mills on `ℝ⁴`. -/
  openai_lattice : type_of% @RH.OpenaiLawBridge.wilsonAction_eq
  /-- Each rational epoch of the billiard is an elliptic curve whose rank is an order of vanishing. -/
  epoch_rank : type_of% @RH.PictureJoins.epoch_order_eq_rank
  /-- The handle of a moving body at a prime is the Kerr hole of that prime. -/
  handle_is_kerr : type_of% @RH.SpinningTop.handle_is_kerr
  /-- Frobenius's sign tells the tennis racket's unstable axis from the two stable ones. -/
  racket : type_of% @RH.SpinningTop.frobenius_reads_stability
  /-- Lehmer's conjecture is that no universe of `Δ` is flat. -/
  lehmer_flat : type_of% @RH.DeltaUniverse.lehmer_iff_never_flat
  /-- The primes of every elliptic curve sample the one-link lattice law of its angle group, at every coupling. -/
  curve_wilson : type_of% @RH.CurveSatoTate.curve_wilson
  /-- The walk on `SU(2)` by the Hurwitz quaternions has the Hecke eigenvalues of level `2`. -/
  walk : type_of% @RH.EichlerLink.eichler_link
  /-- An echo of length `log p` ends after one Euler factor of `p`. -/
  echo_prime : type_of% @RH.IslandJoins.echo_is_prime
  /-- Four dimensions as the shadow of `E₈ ⊕ U` count the primes: `n` is prime iff `240(n³ + 1)` light shadows sit at `n`. -/
  shadow : type_of% @RH.LightVortex.shadows_count_primes
  /-- The Weil form of `ζ` has a gap in every box, and the gap closes as the box grows. -/
  weil_box : type_of% @RH.WeilGap.weil_gap
  /-- The one statement is the local Riemann hypothesis: a step at a prime power is a root exactly when the local factor of every state
  above its vacuum has its zeros on `Re s = ½`. -/
  root_is_local_rh : type_of% @RH.OneTheory.root_iff_local_rh
  /-- The 4D lattice is a strict root of the one statement at each volume and every coupling, for every `SU(N)` ... -/
  volume_root : type_of% @RH.VolumeRoot.volume_root
  /-- ... and a root at each volume does not by itself give one `q` for all volumes. -/
  volume_not_uniform : type_of% @RH.VolumeRoot.exchange_fails
  /-- The photon's `+1` is the primon gas's counterterm: `∏_{p ≤ x}(1 − 1/p) e^{E(1)} → 1`. -/
  photon_counterterm : type_of% @RH.GasCharge.photon_is_counterterm
  /-- Every cyclotomic field is one neutral gas of the primes and `φ(N) − 1` charged ones, right of the line. -/
  cyclotomic_gas : type_of% @RH.GasCharge.cyclotomic_gases
  /-- A prime's density is the fringe pattern of its returns, read from the angle of Frobenius. -/
  prime_fringes : type_of% @RH.InterferenceStitch.density_is_fringes
  /-- With Frobenius on the supersingular curves for its clock, every state is its own mean over time exactly at the Monster primes. -/
  monster_clock : type_of% @RH.InterferenceStitch.frobenius_keeps_iff_monster
  /-- The hole that Frobenius glues at every prime, in every even dimension `D ≥ 4`, is round. -/
  round_hole : type_of% @RH.HoleSheet.frobenius_round
  /-- The corners of the plane's seven colours are the prime ladder at 7, and their lattice is `E₈` with 240 roots. -/
  corners_e8 : type_of% @RH.PlaneSeven.corners_give_e8
  /-- Hasse's bound, derived from causality: the degrees of two endomorphisms of a curve are a displacement of the crystal of light that
  is never faster than light, because the degree is a positive form; for `1` and `−π` it is `(#E(𝔽_p), 1, p)`, and it is not light. -/
  hasse_from_causality : type_of% @RH.NightLight.CurveBody.hasse_from_causality
  /-- Hecke's step at a prime is a Lorentz boost of the crystal of light by `log p`, with a shear and a scale. -/
  hecke_is_boost : type_of% @RH.NightLight.HeckeBoost.hecke_is_boost
  /-- A Hecke cover of a Gowdy universe is a boost and a shear of its shape at every place ... -/
  cover_is_boost : type_of% @RH.NightLight.CoverBoost.cover_is_boost
  /-- ... and for a prime the rapidity is the time by which the cover is early. -/
  cover_rapidity : type_of% @RH.NightLight.CoverBoost.rapidity_is_clock
  /-- The flips a wave of a network misses are the points of its curve. -/
  flips_are_points : type_of% @RH.NightLight.PointsAndTrees.flips_are_points.{0}
  /-- Energy on the network is the rate of missed flips, and only light misses none. -/
  light_misses_none : type_of% @RH.NightLight.FlipRate.light_misses_none
  /-- The heights of the zeros of `ζ` carry no warm state and no shared pure state warm on each side, at any temperature. -/
  zeros_never_warm : type_of% @RH.NightQuantum.JoinedPair.zeros_never_warm
  /-- At every prime level only what is the same at every supersingular curve commutes with the Hecke step. -/
  place_energy : type_of% @RH.NightQuantum.PlaceEnergy.only_constant_every_level
  /-- The waves across a field that makes pairs, in a box, are counted by Riemann and Roch's theorem on the whole numbers: their sum is the
  size of the box times `e^{h⁰(−D)}`, `D` the Arakelov divisor whose degree is the logarithm of that size. -/
  pairs_by_riemann_roch : type_of% @RH.ShrinkingPair.HowOften.across_sum
  /-- Interference on the four rungs, integers, Gaussian integers, quaternions and octavians: ways that add and steps that multiply exist
  only there; the bound on fringes is causality; and the energy of a hop, Wilson's action, a wave on the network, the points of a curve
  and the mass of a round are each what is left of staying against a step, `‖1 − u‖²`. -/
  four_rungs : RH.FourRungs.Pattern

/-- **What follows from accepted Lean not compiled here**, as implications from its named statements. -/
structure Accepted : Prop where
  /-- On constantterm/gln: the primes sample Wilson's one-link law of `SU(2)` through every wave of the billiard. -/
  wave_wilson : type_of% @RH.GLnGalois.wilson_of_wave
  /-- On constantterm/gln: Ramanujan's bound for every wave. -/
  wave_ramanujan : type_of% @RH.GLnWaves.ramanujan_of_gln
  /-- On constantterm/gln: distinct waves give Wilson's area law for `SU(2)` in two dimensions. -/
  area_law : type_of% @RH.DistinctWaves.area_law_from_the_billiard
  /-- On constantterm/gln: Ramanujan's `Δ` is a strict root of the one statement at every prime, `τ(p)² < 4p¹¹`. -/
  delta_root : type_of% @RH.OneTheory.delta_strictRoot_gln
  /-- On constantterm/gln: every wave of the billiard is a root of the one statement at every prime. -/
  wave_root : type_of% @RH.OneTheory.wave_root_gln
  /-- On constantterm/gln: the one statement on every object of the tree, the open gap its last instance. -/
  everywhere : type_of% @RH.OneTheory.everywhere
  /-- On AxiomMath's accepted Lean: primes at most `246` apart, past every `n₀`. -/
  bounded_gaps : type_of% @RH.BoundedGaps.prime_gap_le_246
  /-- On constantterm/gln: the points of the Leech lattice at a prime are what is left of staying against the Frobenius of `Δ`, times `65520/691`. -/
  leech_is_mass : type_of% @RH.FourRungs.leech_is_mass_gln
  /-- On constantterm/gln: a code of length 24 at a prime is light, weighted by its roots, and the mass of `Δ`. -/
  code24_split : type_of% @RH.FourRungs.code24_split_gln

/-- **One theory.** -/
structure Theory : Prop where
  numbers : Numbers
  physics : RH.FrontPage.Physics
  bridges : Bridges
  accepted : Accepted

/-- **Every line is a theorem.** -/
theorem theory : Theory where
  numbers :=
    { zeros := RH.riemann_hypothesis
      dirichlet := @RH.generalized_riemann_hypothesis
      rank := @RH.DensityFunctional.order_curveL_eq_finrank
      parity := @RH.DensityFunctional.sign_eq_neg_one_pow_rank
      congruent := @RH.CongruentNumber.isCongruent_of_mod_eight
      sym_square := @RH.CurveSatoTate.symSquarePNT
      centre := @RH.CurveSatoTate.deepRHCentre_iff_conrad
      abc := @RH.AbcRow.conjecture
      ramanujan := @RH.FltInputs.ramanujan_every_level
      selberg := @RH.WaveSystem.Bump.even_waves
      selberg_count := @RH.WaveSystem.TrackL4.even_cusp_count
      progressions := @RH.PrimesInAP.psiAP_bound_uniform
      jensen := @RH.JensenHyperbolic.jensen_hyperbolic
      weil_positive := RH.Supplied.weil_positivity
      li := RH.Supplied.li_positivity
      rankin := RH.Supplied.rankinDivisible
      golden := @RH.IslandJoins.golden_ends
      ogg := @RH.OggTheorem.ogg
      lehmer := @RH.LehmerClasses.lehmer_lt_396156469247999
      chowla := @RH.ChowlaAll.chowla_two_point.{0}
      erh := RH.AlpogePortErh.erh
      artin := RH.AlpogePortTargets.artinHolomorphy
      dedekind := RH.AlpogePortTargets.dedekindConjecture
      curve_zeros := @RH.DensityFunctional.curveL_zero_re_eq_one
      fermat := RH.BealBridge.fermatLastTheorem
      mordell_weil := @WeierstrassCurve.Affine.fg_point_of_numberField.{0}
      packing_eight := @RH.PackingJoins.spherePackingConstant_eight
      packing_twentyfour := @RH.PackingJoins.spherePackingConstant_twentyFour
      abc_fields := RH.AlpogeP05Bridge.uniformImpl
      twin_Fq := @RH.TwinFq.twinPrimeStatementFq.{0}
      twin_degree_four := @RH.TwinPrime.QuarticNu.degreeFourCount
      tuples_Fq := @RH.PrimeTuples.prime_tuples_odd
      chebotarev := @RH.PrimeTuples.chebotarev_twisted.{0, 0}
      curve_euler := @RH.GasCharge.curve_euler_right
      class_number := @RH.GasCharge.field_gas_at_one
      cavity := @RH.CavityPrimes.cavity_primes
      trees := @RH.NetworkTrees.trees_every_level
      curve_local_rh := @RH.OneTheory.curve_local_rh
      rank_mirror := @RH.NightQuantum.RankMirror.every_curve
      split_primes := @RH.SplitPrimes.split_primes
      network_primes := @RH.NightLight.WalkLaw.primes_law
      network_class_number := @RH.NightLight.TreePole.primes_count_trees }
  physics := RH.FrontPage.physics
  bridges :=
    { covers := @RH.GravityLaw.HoleLattice.cover_isGowdySolution
      covers_are_hecke := @RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp
      one_condition := @RH.PastExtremal.every_level_root
      one_condition_gap := @RH.PastExtremal.uniformGap_iff_root
      four_instances := @RH.OneTheory.four_instances
      band_is_su2 := @RH.OneTheory.band_iff_link
      no_horizon := @RH.OneTheory.curve_no_horizon
      vacuum_horizons := @RH.OneTheory.vacuum_horizons
      lattice_root := @RH.OneTheory.lattice_root_strong
      open_gap_is_root := @RH.OneTheory.open_gap_iff
      openai_lattice := @RH.OpenaiLawBridge.wilsonAction_eq
      epoch_rank := @RH.PictureJoins.epoch_order_eq_rank
      handle_is_kerr := @RH.SpinningTop.handle_is_kerr
      racket := @RH.SpinningTop.frobenius_reads_stability
      lehmer_flat := @RH.DeltaUniverse.lehmer_iff_never_flat
      curve_wilson := @RH.CurveSatoTate.curve_wilson
      walk := @RH.EichlerLink.eichler_link
      echo_prime := @RH.IslandJoins.echo_is_prime
      shadow := @RH.LightVortex.shadows_count_primes
      weil_box := @RH.WeilGap.weil_gap
      root_is_local_rh := @RH.OneTheory.root_iff_local_rh
      volume_root := @RH.VolumeRoot.volume_root
      volume_not_uniform := @RH.VolumeRoot.exchange_fails
      photon_counterterm := @RH.GasCharge.photon_is_counterterm
      cyclotomic_gas := @RH.GasCharge.cyclotomic_gases
      prime_fringes := @RH.InterferenceStitch.density_is_fringes
      monster_clock := @RH.InterferenceStitch.frobenius_keeps_iff_monster
      round_hole := @RH.HoleSheet.frobenius_round
      corners_e8 := @RH.PlaneSeven.corners_give_e8
      hasse_from_causality := @RH.NightLight.CurveBody.hasse_from_causality
      hecke_is_boost := @RH.NightLight.HeckeBoost.hecke_is_boost
      cover_is_boost := @RH.NightLight.CoverBoost.cover_is_boost
      cover_rapidity := @RH.NightLight.CoverBoost.rapidity_is_clock
      flips_are_points := @RH.NightLight.PointsAndTrees.flips_are_points.{0}
      light_misses_none := @RH.NightLight.FlipRate.light_misses_none
      zeros_never_warm := @RH.NightQuantum.JoinedPair.zeros_never_warm
      place_energy := @RH.NightQuantum.PlaceEnergy.only_constant_every_level
      pairs_by_riemann_roch := @RH.ShrinkingPair.HowOften.across_sum
      four_rungs := RH.FourRungs.pattern }
  accepted :=
    { wave_wilson := @RH.GLnGalois.wilson_of_wave
      wave_ramanujan := @RH.GLnWaves.ramanujan_of_gln
      area_law := @RH.DistinctWaves.area_law_from_the_billiard
      delta_root := @RH.OneTheory.delta_strictRoot_gln
      wave_root := @RH.OneTheory.wave_root_gln
      everywhere := @RH.OneTheory.everywhere
      bounded_gaps := @RH.BoundedGaps.prime_gap_le_246
      leech_is_mass := @RH.FourRungs.leech_is_mass_gln
      code24_split := @RH.FourRungs.code24_split_gln }

end RH.OneTheory

/-- info: 'RH.OneTheory.theory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.OneTheory.theory
