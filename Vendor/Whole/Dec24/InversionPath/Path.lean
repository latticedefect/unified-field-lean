import Vendor.Whole.Dec24.InversionPath.HoleJoin
import Vendor.Whole.Dec24.InversionPath.SheetStep
import Vendor.Whole.Dec24.InversionPath.CodeJoin
import Vendor.Whole.Dec24.InversionPath.TwistJoin
import Vendor.Whole.Dec24.InversionPath.ArithJoin
import Vendor.Whole.Dec24.InversionPath.EveryLevel
import Vendor.Whole.Dec24.InversionPath.Degree25
import Vendor.Whole.Dec24.InversionPath.Nodes
import Vendor.Whole.Dec24.InversionPath.Tower
import Vendor.Whole.Dec24.InversionPath.Gluings
import Vendor.Whole.Dec24.InversionPath.Copies
import Vendor.Whole.Dec24.InversionPath.FourCorners
import Theorems.Thm_RH_PhaseIndependence_phi_rpow_e_of_schanuel

/-!
# The path of one inversion: from the sheet swap to the codes and to the arithmetic of `a + b = c`

`turok_rung` makes the rung `D` a universe of Boyle–Turok's family: with `(λ, κ, r) = (1, D/3, D − 1)` the two Friedmann
turning points are the doubled horizons of the rung, the Frobenius pair `{1, D − 1}`.

`inversion_path` states the path as one conjunction on shared objects: the sheet swap `m ↔ 1/m` is the inversion of a
hole and a step of the Brandt graph at 167; the rung's hole is that hole; its inversion is the shift of a bit whose
characters are the rows of `hole`; the bits tensor to the code tensor; the code's transform applied twice is the
Frobenius trace of the rung; the bits are the lattices `ℤ, ℤ², D₄, E8`; the inversion in `𝔽₈`, used as a twist, glues
three Hamming codes into the Golay code and three `E8` into a rootless lattice of rank 24; and the twist's transform
counts the points of a curve over `𝔽₈`, within Hasse's bound. Then the arithmetic: the sheet-swap quotient at the modulus
`−B/A` is the Frey curve of `A + B = C`; at a prime of good reduction that curve is a hole with complex horizons the
inversion exchanges; abc, which is Szpiro's inequality for Frey curves, is fixed by the swap of the modulus; Beal's
theorem empties Szpiro's line of perfect powers and bounds the dimension in which the cold hole's three numbers are
exponents of a coprime solution; and the phases the inversion negates, `½ log p` and the Frobenius angles, are the
logarithms OpenAI's transcendence statements make independent. At every odd prime the sheet swap is a step of the
supersingular graph and the supersingular cells are Frey curves; and the local factor of the degree-25 function in the
Selberg class, read on the modulus, carries the golden rung.

On the proof path: it is the statement that one involution, read in turn on the universe, the hole, the bit and the
field with eight elements, carries the sheet swap to the codes, and read on the modulus carries it to abc, Beal and the
transcendence of the phases.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.OpenAIERH.Tensor RH.HeckeHoles RH.SheetSwap RH.CMCorners

/-- **The rung is a universe of Turok's family.** For `D ≥ 2`, the Friedmann turning polynomial with
`(λ, κ, r) = (1, D/3, D − 1)` vanishes at the doubled horizons of the rung `D`, which are `1` and `D − 1`, and Turok's `x`
at the modulus `D − 1` is `D²/(D − 1)`. So at the rung of a prime `p` the modulus is `p` and the turning points are the
Frobenius pair `{1, p}`. -/
theorem turok_rung {D : ℝ} (hD : 2 ≤ D) :
    turning 1 (D / 3) (D - 1) (2 * kerrRm (rungMass D) (rungSpin D)) = 0 ∧
      turning 1 (D / 3) (D - 1) (2 * kerrRp (rungMass D) (rungSpin D)) = 0 ∧
      2 * kerrRm (rungMass D) (rungSpin D) = 1 ∧ 2 * kerrRp (rungMass D) (rungSpin D) = D - 1 ∧
      turokX (D - 1) = D ^ 2 / (D - 1) := by
  obtain ⟨h1, h2, -, -⟩ := rung_frobenius hD
  refine ⟨?_, ?_, h1, h2, ?_⟩
  · rw [h1]
    unfold turning
    ring
  · rw [h2]
    unfold turning
    ring
  · unfold turokX
    ring

/-- **The path of one inversion.** In order: Turok's modulus and its swap are the two roots of a Hecke quadratic; the
swap is the inversion of a hole; the rung is such a universe; over `𝔽₁₆₇²` the swap is a step of `brandt167`, with the
steps at `j = 1728` and into `j = 0`; the code chain's hole is the Kerr module's hole and the rung's horizons are its
zeros; the hole is the character table of the inversion; the cube's character matrix is the tensor power of the hole;
the code transform applied twice is the Frobenius trace of the rung `2^m`; the Frobenius inversion doubles the torus of
`PSL(2, 𝔽_q)` to `2^m`; the lattices of `0, 1, 2, 3` holes have `2, 4, 24, 240` minimal vectors and determinant one
exactly at three; the Golay code is three copies of the rung-3 tensor glued with the inversion of `𝔽₈`; the same glue on
three `E8` has no roots; the twist is inversion in `F8` with Kloosterman sums as its transform; each coefficient counts
the points of a curve over `F8`; and it obeys Hasse's bound. Then, on the modulus: the Frey curve of `A + B = C` and the
time torus at `−B/A` satisfy the level-2 modular equation, and `−A/B` has the same `x`; for `5 + 27 = 32` at 167 that is
the edge from cell 0 to cell 1 of `brandt167`; at a prime of good reduction the Frey curve has `a_p² < 4p` and the
inversion exchanges its two complex horizons; the height and the logarithmic radical of `1/x` are those of `x`; OpenAI's
abc is Szpiro's inequality for Frey curves, and it holds; perfect powers sit on Szpiro's line and Beal's theorem leaves
none; the Kerr surface gravity vanishes exactly at the fixed point of the inversion, and the cold hole's three numbers
are exponents of a coprime solution exactly up to dimension 8; the touch of the rung of a prime is `½ log p` and the
inversion negates it; under OpenAI's statement on `π` and the prime logarithms the touches and `π` are algebraically
independent; the Frobenius angles of one Frey curve at distinct good ordinary primes are linearly independent with `π`,
and algebraically independent under OpenAI's logarithm statement; and under Schanuel's conjecture `log φ`, `e`, `φ^e`,
`π` are algebraically independent; in every characteristic `q ≠ 2` the time torus is supersingular exactly when its
sheet-swap quotient is, the Frey curve exactly when its time torus is, and the supersingular `j`-invariants are those of
the Frey curves `E_{1,−t}` at the roots of Deuring's polynomial; Turok's `x` at the modulus `e^{2πi/n}` is `ladderS n`;
and the degree-25 local factor carries the golden quadratics, whose traces satisfy the quadratic of the golden plane at
167, at 25 and at every multiple of five; and the nodes of that function have 25th powers in an arithmetic progression,
squared ratios outside `ℚ(√5)` and no least gap, while `E8` under the order-5 part of its Coxeter element is two copies
of the companion of the fifth cyclotomic polynomial; and the degree-25 local factor is the second level of the tower
`5, 25, 125, …`, each level the one below glued to five copies of itself, with the golden pair at the bottom of every
level; and the fivefold turn of `E8` is a Turyn twist, three copies of `E8` glued by it forming an even unimodular
lattice of rank 24 without roots, while the order-3 and order-6 parts of the Coxeter element are not; and the same gluing with `n ≥ 3` copies has no
roots, in particular four copies at rank 32; and four copies of `E8` are a plaquette of plaquettes: `E8` is four planes
on the corners of a plaquette, four copies of `E8` are glued by the same corner rule whatever the twist, the result is
even of determinant `±1` without roots, the rule repeats at every level, and the fluxes of four cubes at a face obey it.
Each conjunct is a theorem of the tree, stated on the same hole, the same code, the same modulus and the same
inversion. -/
theorem inversion_path :
    (∀ m : ℝ, m ≠ 0 →
      m ^ 2 - (turokX m - 2) * m + 1 = 0 ∧ (1 / m) ^ 2 - (turokX m - 2) * (1 / m) + 1 = 0) ∧
    type_of% (@turok_swap_is_inversion) ∧ type_of% (@turok_rung) ∧
    type_of% (@sheet_swap_brandt_step) ∧ type_of% (sheet_step_1728) ∧ type_of% (sheet_step_zero) ∧
    (∀ M a : ℝ, kerrRp M a = RH.KerrComplexTime.rp M a ∧ kerrRm M a = RH.KerrComplexTime.rm M a) ∧
    type_of% (@rung_horizons_kerrDelta) ∧
    type_of% (@hole_is_inversion_character) ∧ type_of% (@codeMat_eq_tpow) ∧
    type_of% (@walsh_walsh_frob) ∧ type_of% (@frob_inversion_doubles) ∧
    type_of% (@RH.CodeDescent.units_tower) ∧ type_of% (@RH.CodeDescent.latDet_eq_one_iff) ∧
    type_of% (@RH.Turyn.golay_from_tensor) ∧ type_of% (@RH.Turyn.leech_from_three_E8) ∧
    type_of% (@twist_is_kloosterman) ∧ type_of% (@golay_twist_counts_points) ∧ type_of% (@golay_twist_hasse) ∧
    type_of% (@frey_is_sheet_quotient.{0}) ∧ type_of% (abc_triple_step_167) ∧
    type_of% (@frey_hole_inversion) ∧ type_of% (@abc_height_inv) ∧
    type_of% (RH.FreyStitch.abc_iff_freySzpiro) ∧ type_of% (RH.FreyStitch.freySzpiro) ∧
    type_of% (RH.BealBridge.beal_on_shtuka) ∧
    type_of% (@cold_kerr_fixed_point) ∧ type_of% (@RH.QueensKerr.triple_solution_iff) ∧
    type_of% (prime_touch_inversion) ∧ type_of% (RH.PhaseIndependence.prime_touches_real_of_piPrimeLogs) ∧
    type_of% (@frey_angles_linearIndependent.{0}) ∧ type_of% (@frey_angles_of_logIndependence) ∧
    type_of% (RH.PhaseIndependence.phi_rpow_e_of_schanuel) ∧
    type_of% (@sheet_swap_ss_iff.{0}) ∧ type_of% (@frey_ss_iff_time_torus.{0}) ∧ type_of% (@ss_cells_are_frey.{0}) ∧
    type_of% (turokX_root_of_unity) ∧ type_of% (degree25_golden) ∧ type_of% (nodes_compared) ∧
    type_of% (fractal_tower) ∧ type_of% (gluings_compared) ∧ type_of% (@gluedN_min) ∧
    type_of% (four_copies_fivefold) ∧ type_of% (plaquette_of_plaquettes) :=
  ⟨fun _ hm => turok_hecke hm, @turok_swap_is_inversion, @turok_rung, @sheet_swap_brandt_step, sheet_step_1728,
    sheet_step_zero, fun M a => ⟨kerrRp_eq_rp M a, kerrRm_eq_rm M a⟩, @rung_horizons_kerrDelta,
    @hole_is_inversion_character, @codeMat_eq_tpow, @walsh_walsh_frob, @frob_inversion_doubles,
    RH.CodeDescent.units_tower, RH.CodeDescent.latDet_eq_one_iff, RH.Turyn.golay_from_tensor,
    RH.Turyn.leech_from_three_E8, twist_is_kloosterman, golay_twist_counts_points, golay_twist_hasse,
    @frey_is_sheet_quotient.{0}, abc_triple_step_167, @frey_hole_inversion, @abc_height_inv,
    RH.FreyStitch.abc_iff_freySzpiro, RH.FreyStitch.freySzpiro, RH.BealBridge.beal_on_shtuka,
    @cold_kerr_fixed_point, @RH.QueensKerr.triple_solution_iff, prime_touch_inversion,
    RH.PhaseIndependence.prime_touches_real_of_piPrimeLogs, @frey_angles_linearIndependent.{0},
    @frey_angles_of_logIndependence, RH.PhaseIndependence.phi_rpow_e_of_schanuel,
    @sheet_swap_ss_iff.{0}, @frey_ss_iff_time_torus.{0}, @ss_cells_are_frey.{0}, turokX_root_of_unity, degree25_golden,
    nodes_compared, fractal_tower, gluings_compared, @gluedN_min, four_copies_fivefold, plaquette_of_plaquettes⟩

end RH.InversionPath
