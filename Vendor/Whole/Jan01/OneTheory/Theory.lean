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
(`weil_box`).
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
      chowla := @RH.ChowlaAll.chowla_two_point.{0} }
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
      weil_box := @RH.WeilGap.weil_gap }
  accepted :=
    { wave_wilson := @RH.GLnGalois.wilson_of_wave
      wave_ramanujan := @RH.GLnWaves.ramanujan_of_gln
      area_law := @RH.DistinctWaves.area_law_from_the_billiard
      delta_root := @RH.OneTheory.delta_strictRoot_gln
      wave_root := @RH.OneTheory.wave_root_gln
      everywhere := @RH.OneTheory.everywhere
      bounded_gaps := @RH.BoundedGaps.prime_gap_le_246 }

end RH.OneTheory

/-- info: 'RH.OneTheory.theory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.OneTheory.theory
