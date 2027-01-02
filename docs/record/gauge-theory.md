# Gauge theory and the mass gap

The four-dimensional lattice: where a gap is proved, what weak coupling needs, confinement, and light against gluons.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [The Yang–Mills gap](https://latticedefect.github.io/unified-field-lean/yangmills.html), [Holes, tori and ζ](https://latticedefect.github.io/unified-field-lean/torus.html).

**On this page**

- [The picture, from strong coupling to the continuum](#the-picture-from-strong-coupling-to-the-continuum)
- [Gauge theory](#gauge-theory)
- [The mass gap](#the-mass-gap)
- [A mass gap in four dimensions on an explicit range, and a coarse theory that confines from every coupling](#a-mass-gap-in-four-dimensions-on-an-explicit-range-and-a-coarse-theory-that-confines-from-every-coupling)
- [The four-dimensional gap on an explicit range, and the weak-coupling gap as one doubling of scale](#the-four-dimensional-gap-on-an-explicit-range-and-the-weak-coupling-gap-as-one-doubling-of-scale)
- [A gap at weak coupling, on a small torus with a unit of flux](#a-gap-at-weak-coupling-on-a-small-torus-with-a-unit-of-flux)
- [What the one-box inequality is](#what-the-one-box-inequality-is)
- [The one doubling is no easier than the gap, and in two dimensions it is exact](#the-one-doubling-is-no-easier-than-the-gap-and-in-two-dimensions-it-is-exact)
- [From every coupling the coarse theory confines, so the gap and the area law wait for one comparison](#from-every-coupling-the-coarse-theory-confines-so-the-gap-and-the-area-law-wait-for-one-comparison)
- [At every electric coupling there is a gap, if the magnetic one is small](#at-every-electric-coupling-there-is-a-gap-if-the-magnetic-one-is-small)
- [A gauge theory in four dimensions whose plaquette weight is a Hecke step, with a mass gap](#a-gauge-theory-in-four-dimensions-whose-plaquette-weight-is-a-hecke-step-with-a-mass-gap)
- [Confinement at strong coupling is a statement about an error-correcting code](#confinement-at-strong-coupling-is-a-statement-about-an-error-correcting-code)
- [Wilson loops are bounded by Penrose mining](#wilson-loops-are-bounded-by-penrose-mining)
- [The area law, and the Penrose process](#the-area-law-and-the-penrose-process)
- [The gap of the 4D lattice is one box condensing at its own temperature](#the-gap-of-the-4d-lattice-is-one-box-condensing-at-its-own-temperature)
- [Blocking keeps the box condensed, in purity; exactly so in two dimensions](#blocking-keeps-the-box-condensed-in-purity-exactly-so-in-two-dimensions)
- [The box defect computed exactly on the primes](#the-box-defect-computed-exactly-on-the-primes)
- [The big table and the small table are one box, up to the heat of the step](#the-big-table-and-the-small-table-are-one-box-up-to-the-heat-of-the-step)
- [A twist on the wall of a block loses a fixed amount at each of the first ½ log₂ β doublings, and light does not lose it](#a-twist-on-the-wall-of-a-block-loses-a-fixed-amount-at-each-of-the-first--log-β-doublings-and-light-does-not-lose-it)
- [The curvature of SU(2) takes a fixed bite out of the coupling each time the lattice is unfolded, and light has none](#the-curvature-of-su2-takes-a-fixed-bite-out-of-the-coupling-each-time-the-lattice-is-unfolded-and-light-has-none)
- [The gluons' defect has a place on the amplituhedron's cell](#the-gluons-defect-has-a-place-on-the-amplituhedrons-cell)
- [Light may be turned by any angle, the gluons of SU(2) only by a half turn](#light-may-be-turned-by-any-angle-the-gluons-of-su2-only-by-a-half-turn)
- [Colour carried on the fine links is lost after a length of about β, along one line or averaged over many](#colour-carried-on-the-fine-links-is-lost-after-a-length-of-about-β-along-one-line-or-averaged-over-many)
- [The gap as an angle, and a quark's pair](#the-gap-as-an-angle-and-a-quarks-pair)
- [In two dimensions the flux sector of the torus is the torus at four times the area](#in-two-dimensions-the-flux-sector-of-the-torus-is-the-torus-at-four-times-the-area)
- [The SU(3) torus is an Eisenstein series at a point with complex multiplication](#the-su3-torus-is-an-eisenstein-series-at-a-point-with-complex-multiplication)
- [The rapidity of the step is the lattice spacing](#the-rapidity-of-the-step-is-the-lattice-spacing)
- [What comes home turned has a mass](#what-comes-home-turned-has-a-mass)
- [The gap as an index that changes only at a resonance](#the-gap-as-an-index-that-changes-only-at-a-resonance)
- [From the passage, one compression and finitely many steps at one coupling](#from-the-passage-one-compression-and-finitely-many-steps-at-one-coupling)
- [The Poincaré inequality of the gauge group, and the gap for SU(3) and SU(N) at strong coupling beyond the tree's range](#the-poincaré-inequality-of-the-gauge-group-and-the-gap-for-su3-and-sun-at-strong-coupling-beyond-the-trees-range)
- [Curvature against the pull of the action: the gap, the strip, the area law and Poincaré's inequality for every SU(N)](#curvature-against-the-pull-of-the-action-the-gap-the-strip-the-area-law-and-poincarés-inequality-for-every-sun)
- [Classical theorems first proved in Lean here](#classical-theorems-first-proved-in-lean-here)
- [The twisted box at one loop: an exact purity, one transfer matrix, and a tunnelling](#the-twisted-box-at-one-loop-an-exact-purity-one-transfer-matrix-and-a-tunnelling-2026-12-31)

## The picture, from strong coupling to the continuum

**The object.** Space and time are a lattice. On each link sits an element of the gauge group; for SU(2) that is a point of the
three-sphere. The four links round a plaquette multiply to a turn, and the action measures how far that turn is from none: it is the
curvature. `β` is the stiffness against curvature. In a box, going once round in time is a trace over states. The top state is the
vacuum, the next is the lightest glueball, and the gap is the distance between them.

**Strong coupling.** The points are spread over the sphere. A tube of colour costs a fixed amount for each link, so the lightest thing
is the smallest closed tube, four links round one plaquette (`mass_four_links`). Doubling a box costs `e^{−m a}`, one glueball going once
round it. The gap is proved here, in every volume, for SU(2) up to `β = 11/25`, for SU(3) up to every `β < 9/40` and for every SU(N) with `N ≥ 4` up to every `β < N²/40`:
there the group's own curvature makes a link forget its neighbours faster than the action makes it remember them.

**Towards weak coupling.** The points gather round the identity and the sphere looks flat. What is left of its curvature is that turns do
not commute. Light has the flat part and not this. The glueball grows in lattice units while its physical size stays, so the gap in
lattice units falls like the spacing.

**What could go wrong, and where it would be seen.** Between the two the theory could change phase. On the real couplings nothing shows
before it happens. In the complex coupling it does: the partition function of a box is an entire function of `β`, and at a transition the
zeros of larger and larger boxes come down to the real axis (`zeros_reach_axis`). If they stay away, the gap at strong coupling is carried
along the axis by ellipses with their foci on it, by Hadamard's three lines, to every coupling (`gap_of_noZeros`). This is Tom's Vitali
door. By hand, to leading order, a shift of `β` by `iη` turns the size of the box by the angle `3π²η/11`, so a zero stays at one distance
from the axis for boxes of every size, and at `η = 0.58` the box would be turned from Euclidean to real time.

**The gap is a strip.** The partition functions of the boxes `n × L³` are one function of the length `n`, with a complex time. The vacuum
puts a pole in it, and the gap is the width of the strip beside that pole that holds no other: at every coupling, for every SU(N), with no
hypothesis (`RH.GapStrip.gap_iff_strip`). For SU(2) up to `11/25` one strip serves every volume (`strip_su2`). The strip in the coupling is
a second one. It gives the gap, and it is proved where `|Re β| < 1/18`, with one width for every SU(N) and every volume (`strip_sites`,
`noZeros_base`): the phase of the partition function is passed from a link to its eighteen neighbours and loses some at each pass. For SU(3) it reaches `2/27` (`RH.SU3Floor.noZeros_su3`): a plaquette of three colours never turns past the centre `ωI`, so its function, centred, spreads three quarters as far.

**And back.** The strip in the coupling is proved as far as the gap is, in every large box: for `Re β` below `11/25` for SU(2)
(`RH.GapToStrip.noZeros_su2`), below `9/40` for SU(3) and below `N²/40` for `N ≥ 4` (`RH.CurvatureGap.noZeros_ranges`). What proves the gap there is that far links are nearly independent in every region with every boundary
(`mix_su2`). A held link then turns the phase of the partition function only through what is near it, so no region of any size reaches a
zero (`strip_of_mix`). The time links go last: a gauge transformation moves the value of one half way round the torus, where nothing remembers
it (`time_real`). The width this gives is tiny, about `10⁻⁶⁵`. That the gap of the torus alone, without the mixing, gives the strip is not proved.

**The fabric of flips.** Take the picture down to links that flip, the same at every size: a cell is two by two tiles, each tile four smaller
cells on one edge. On this lattice a doubling is exact (`RH.FractalFabric.cell_exact`). SU(2) forgets the edge of a large enough cell at
every stiffness, with an area law, and nothing is assumed (`forgets_all`, `area_law`); light on a line remembers it at every size
(`light_remembers`). What decides is the heat of a flip: a stiff link still wanders by its temperature, and where turns do not commute the
wander has a price, the same at every doubling (`flip_heat`, `drift`). On `ℤ⁴` cubes close, and on paper a
screening gives about a tenth of the drift back; no theorem bounds that part.

**What closing cubes does.** To leading order at weak coupling a closed surface that carries the turn of a loop takes a third of a unit.
Walls that carry none of it, which light cannot see, give back: closing one box into four cubes returns `3/16` of the `5/9` it takes. A ring
of four closed cubes round a single cell takes nothing and gives back `1/144`. Without leading order: for every weight and in every compact
group such a ring is largest where the loop does not turn (`RH.FractalFabric.ring_le`), and where turns commute it does not see the loop
(`ring_light`), so it never helps SU(2) to forget (`ringed_stiffer`). With more than `144` closed rings on each tile the fractal fabric would,
to leading order, stiffen at each doubling and not forget. That flips do not commute is therefore not enough for a gap; how many idle walls
the net has matters.

**The count on `ℤ⁴`.** A turn lies in one sheet of the grid, and two of the four directions point off it. At every coupling, in every volume
and for every value of the other links, the SU(2) links along one direction weigh most where the others do not turn
(`RH.OffSheet.heavy_le`; on any finite graph, `walls_le`): links off a sheet give stiffness back and never take any. To leading order at weak
coupling they split off exactly as free charges (`off_sheet_split`), and the sheet takes more than `24` times what one direction gives back,
at every turn (`taken_gt`). The grid has two, so the known `12` to `1` is `24` to `2`; with `22` further directions, one link long at each
site, nothing would be left (`balance_iff`). Finite blocks up to side `32` agree (`compute/z4_drift.py`). How much is given back at a finite
coupling is not bounded.

**The words of the cell in a steady flux.** The sixteen words of four letters on the cell of `Gr(2, 4)` are the states that can go round. In a
steady turn the lowest level of a word is its number of ones less one, so only `0000` lies below zero (`RH.FluxWords.below_iff`), and every
code of states has that word (`one_glug`): a steady flux is no resting place. On a closed sheet there is one such level for each unit of flux
(`compute/flux_levels.py`). Each of the fourteen words that are not constant gives back in the flux exactly what it weighs on the cell
(`word_same`), so the drift of a code of states is the weight of the words it lacks (`code_drift`), `|C|(A₂/4 + A₄/3)` in the dual code
(`dual_drift`), and it is zero only for all sixteen, the amplituhedron's theory (`drift_zero_iff`).

**One unit of flux at rest.** On `(ℤ/L)⁴` there is a continuous path from the steady SU(2) flux of `q` units to nothing on which the action,
with 't Hooft's sign free, never rises, and on which every face turns by the same amount at every moment (`RH.GlugRest.settles`). The flux
drains evenly and does not gather. With `q` odd it leaves the sign `−1` on exactly one face of each parallel sheet, `L²` in all, which is the
least there can be (`rest_faces`, `rest_count`, `area_le`); with `q` even it leaves nothing. A flux of light cannot drain (`light_holds`). The
field that is left is the one of the twisted torus, round which no colour can stand still (`RH.TwistedTorus.twisted_torus_gap`). What the sign
costs at a finite coupling on large blocks is open.

**Two crossed units.** With one unit through the planes `0, 1` and one through `2, 3` the flux cannot drain. On every block `(ℤ/L)⁴` the least
twisted action lies between `2` and `π²` (`RH.Clog.clog_between`): a block never makes such a clog cheaper than one single site does (`point_le`,
`unit_two`), and the steady flux in both sheets costs `2L⁴(1 − cos(π/L²)) < π²` (`both_price`). So its weight is at most `e^{−2β}` whatever the
size (`clog_weight`). Computed, the least cost is `7.841`, `9.661`, `9.799` at the sides `2`, `3`, `4`, and on a long block the clog is a lump as
wide as the short sides (`compute/crossed_flux.py`). That such clogs make the gap is open.

**The clog's price is `π²`.** The least cost of two crossed units tends to `π²` as the block thickens (`RH.ClogLimit.clog_limit`), and for every
`ε > 0`, from some size on, the partition function of the clog is at most `e^{−(π² − ε)β}` at every coupling (`clog_rate`). A cheapest field on a
large block has its curl spread over the block (`calm`). Its charge, the signed sum of the twenty-four ways through a cell, is at most twice its
cost (`charge_le`) and hardly changes when the links move (`drift`). Cut along a slice the field closes up to a turn that changes sign half way
round; the charge is the flux through the layer where the turn has real part `0`, and that flux is an odd number of half turns (`odd_flux`). The
size from which it holds is not known, and the blocks have four equal sides. On a few steps the clog is a few flips and costs less.

**The clog has one hand.** The 4D Dirac spinor is two Weyl spinors, one for each factor of `Spin(4) = SU(2) × SU(2)`, and those factors act on the
self-dual and anti-self-dual plaquette planes, three each. The charge is `‖F⁺‖² − ‖F⁻‖²` and the cost `‖F⁺‖² + ‖F⁻‖²`, so `charge_le` is the
inequality between the two hands, and its remainder is the defect of one hand: `σ · charge + hand σ ≤ en/2` for every unit field
(`RH.DiracHands.hands_le`), and with no defect each face carries its crossed face's curl round the corner, `F_ab = −σ ε_abcd F_cd` near the identity
(`face_of_hand`). The cheapest clog meets the bound in the limit, so on large blocks one of its hands has a defect below any `ε`
(`RH.ClogLimit.cheapest_one_hand`, through `cut_charge`): it is a self-dual fractional instanton of charge one half. The thick clog's core is
't Hooft's self-dual field of constant curvature, and its `461` is the two-handed join to the walls; a field one-handed everywhere between walls at
rest, the non-abelian instanton on `T² × R²`, would bring the string's price to `π²`.
The string's rate is in fact the least price of a clog between walls at rest: such a cheapest clog exists by compactness
(`RH.ThickClog.exists_rest_min`, as `RH.ClogLimit.exists_least` finds the closed one), and the area law holds at its price plus any `ε`
(`rest_area`). That price is below `461` (`restPrice_lt`) and, computed, `6.67`, `9.07`, `9.47` at the thicknesses `2`, `3`, `4`.
With the walls a fixed `5l` apart that price tends to a hair above `π²`, not to `π²`: the one-handed field comes back to rest only in the limit,
pulled back by the twisted sheet at the rate `π/l`, and the walls cut off its tail. As the walls recede the price falls to the far price
(`RH.ThickClog.recede_tendsto`, `priceB_mono`), and it is the far price whose limit should be `π²`; computed, the tail at `5l` is worth `3·10⁻⁵`
and `1·10⁻⁵` at `l = 2, 3`. The cheapest clog's turn across the tile is a Kerr phase (`RH.KerrClog`): read as `cos θ = tanh y`, `y` steps by the pull
`m = 2 arsinh(sin(π/2l))` from row to row (computed, to four digits at `l = 2`); the turn `π/2 + gd(m d)` is the phase `tanh y + i sech y` of a Kerr
hole (`kturn_kerr`), the one orbit of `θ′ = m sin θ` (`flow_unique`), and its twist adds up to `π`; `l·m → π` (`pull_tendsto`). The flip cannot leak out of the short ring: on any field of the twisted sheet the commutator of its two lines is the inverse of its faces
carried to the corner (`RH.ThickClog.stokes`), so at rest the lines anticommute and the ring frees its flip only by turning its faces, by at least
`2` in all (`ring_le_faces`, `free_ring_cost`); with one hand each face turns exactly as far as its crossed face (`RH.DiracHands.one_hand_turns`),
so what the short ring gives up the long turn takes. The two frames are one in `RH.HandJoin.hand_over_one`: in an `SU(2)` field one-handed relative to its twist, the short lines depart from
the flip only by the total turn of the long faces crossed with the sheet, so a ring set free costs the long plane a turn of at least `2`
(`free_ring_long`); for any field the defect of one hand is charged (`hand_over_approx`). The defect it charges is bounded by Bogomolny's inequality in the same frame (`RH.HandJoin.handsS_le`): the cheapest clog on the twisted torus
has a hand whose defect is at most twice its price less its charge, below `2π² − |charge|` (`cheapest_defect`); it is small exactly when the charge,
read with the twist, reaches `2π²`. Read with the twist that each way picks up where it crosses a twisted sheet out of order (`RH.HandJoin.chargeT`, the charge of the double divided by `16`, `lift_charge`), it does: every cheapest clog on a large enough block has `|chargeT| ≥ 2π² − ε` and a hand whose defect, with the same weights, is at most `ε` (`charge_floor`, through `cut_half`: the charge read from a cut is half the double's, and `low_eq`: the least cost on the double is `64 ·` the least price). The hand-over holds with those weights, because the way it uses, the first, picks up no twist (`RH.HandJoin.eps_first`); summed over the places, the short rings' distance from the flip is at most `L²` times the long faces' total turn plus `L⁴ √(8 · defect)` (`hand_over_mean`), so for the cheapest clog the hand-over holds on average with error `√(8ε)` (`cheapest_hand_over`), and a free ring costs the long plane at least `2 − √(8ε)` per sheet (`cheapest_free_ring`). The cheapest clog's rings are not free at any side computed (`compute/clog_rings.py`, sides `1` to `5`): on the smallest blocks one plane's rings rest and the other's are free, and from side `3` on the two lines of each sheet fail to commute by about `1/L`, which costs less than the abelian clog, where every ring is free.

**From `L` to `2L`.** At a fixed side the weight of the clog falls like `e^{−e(L)β}`, `e(L)` the least cost there (`RH.ClogStep.count_rate`). As
`e(L)` climbs to `π²`, there is no factor `λ > 0`, however small, by which the weight is kept at every doubling from some size and some
coupling on (`no_uniform_step`). A Monte Carlo from side `2` to side `4` has it grow by `e^{2.0}` at `β = 2.25` and fall from `β ≈ 3.3` on
(`compute/clog_count.py`). So the growth that would make clogs common at every coupling can be asked only of blocks that are large for their
coupling, from about `L = 1.6 β^{1/4}` on (a reading of the computed prices). There it is **open**: the bounds here lose a power of `L`, and the
one bound whose constant does not grow with `L`, the cube bound, is for the box with no flux.

**One step of the grid.** Links taken two by two carry a field of a twist class on the side `2L` to a field of the same class on the side `L` (`RH.SwapGrowth.sign_kept`), and
in the mean over the sixteen ways to lay the coarse grid the action never rises (`action_falls`). So the price of a clog does not fall when the block doubles, and it is at least
`π² − K/L^{1/4}` with one `K` for every `L` (`price_mono`, `price_rate`): from `L` on all doublings together raise it by at most that (`later_error`). What the grid takes from
the clogs at a doubling is bounded; what the fluctuations give them is not proved.

**What the jitter gives.** Around the steady clog on a cube the two colours that go round in the flux have Landau's levels, and gluons less ghosts add up to `2 + 1/(2 sinh² x)`
(`RH.SwapGrowth.swap_heat`; the list of levels is cited). Against the vacuum on the same cube the two volumes cancel and `11/6 = 2 + 2ζ(−1)` is left (`volume_cancels`,
`screening_zeta`), so to leading order one doubling multiplies the weight of a clog by `2^{11/3}` (`jitter_gain`): two levels at zero worth `2⁴`, less the screening `2^{1/3}`. That is
the price `π²` times the fall of the coupling (`gain_is_running`), as was computed before for the twist on the walls of a block (`LIVE_PROOF.md` §2). On Wilson's lattice the determinants give the power `11/3 + 9/L²`
(`compute/swap_jitter.py`). The two lowest levels are left out there: on the grid they lie at
`−π²/L⁴`, so the steady clog is a saddle and the cheapest one lies lower. A colour that does not go round, and so light, gains nothing. Beyond the leading order nothing is proved.
Clogs that become common would give confined flux, one half of the one-box test (`smallBox_of_sectors`); the gap of the states without flux is the other half.

**The long sides double for nothing.** On `M × M × l × l` with one unit of flux through the short square the number of clogs is multiplied by four, up to the fraction
`e^{−r}` of itself, when both long sides double: for every thickness `l`, every `β ≥ K l¹² (1 + log l)¹⁴` with one `K`, and every
`M ≥ 240 l (1 + log l)(βl² + r)` (`RH.SwapGrowth.long_doubling2`, on the boxes of `pass_window`). So clogs have a density `κ(l) > 0` on the long sheet (`density_close`), and when all four sides double their number is multiplied by
`4 κ(2l)/κ(l)` (`full_step`). The growth asks only that `κ(2l) > κ(l)/4` (`thickness_decides`). By hand, light has exactly `1/4`, so the long directions do not tell it from
gluons and colour can enter only in the thickness. That inequality is **open**; it can hold only once `l` is large for its coupling. By hand the
place is `l ≈ 1.6 β^{1/4}`, where the turn of a face in a clog is as small as the turn every face makes by itself; the proved boxes reach a multiple of `β^{1/(12+δ)}` for every
`δ > 0` (`window_power`). A Monte Carlo sees the gain on the far side of that place: with all four sides doubled the number of clogs grows from thickness `3` to `6` by a factor between `2.9` and `1.7` for `β` from `2.4` to
`3.2`, and from `2` to `4` it stops growing near `β = 2.7` (`compute/tube_swaps.c`; long sides `8`, a measurement and not a proof).

**Clogs make the string.** On a closed block with any four sides, at every coupling, the share of the electric flux string is the mean of `(−1)`
to the number of clogs on the sheet it sweeps (`RH.ClogString.string_is_parity`), a clog being a sign on all faces over one place. With the
links held the places are independent coins (`coins`), so the share is at most `tanh(β N₀N₁)` to the area `N₂N₃` of the sheet (`string_area`): the
string costs at least `e^{−2βN₀N₁}` for each unit of its area, `N₀N₁` the area across it (`string_cost`; for the tree's flux levels on `(ℤ/L)⁴`,
`grid_string`). With one unit of flux in the box `L⁴` its cost closes as `β` grows at a rate between `2` and `π²` (`string_price`). A Monte Carlo
on blocks `2² × a × T` finds the lumps countable, their parity the sign of the string, and the cost twice their number where they are rare
(`compute/clog_string.py`). The bound falls away as the area across the string grows, so this is not a string on `ℤ⁴`.

**Thick clogs.** On a block `l × l × 5ln × 5lm` with one unit of flux through the short sheet the price does not grow with the thickness: for
every `l` there are `c₀ > 0` and `β₀` such that at every `β ≥ β₀` the string's share is at most `2 exp(−c₀ e^{−461β} A)`, `A` the area of the long
sheet (`RH.ThickClog.thick_cost`). The long sheet is cut into tiles; most of them are nearly at rest (`tiles_le`), all tiles at rest are gauge
transforms of one (`tile_rigid`), and an explicit clog fits between walls at rest for less than `461` at every thickness (`trial_cost`). Any
other clog between such walls gives its own price (`area_of_clog`); computed, the cheapest costs `6.67`, `9.07`, `9.47` at the thickness `2`, `3`,
`4`, on the way to `π²` (`compute/thick_clog.py`). How `c₀` and `β₀` depend on `l` is open, and with it the string on `ℤ⁴`.

**The continuum.** The gap in lattice units has to fall no faster than the spacing. That is a statement on one box, that its cost follows
the running coupling (`RunBound`). With it there is a small box of fixed physical size, a gap in physical units on every large torus, and
with ym_gap's door existence with a mass gap at SU(3) (`physicalBox_of_run`, `gap_in_units_su2`, `start_to_finish_su3`).

| | statement | status |
|---|---|---|
| 1 | a small box at strong coupling | proved |
| 2 | no zeros of the boxes near the real couplings, up to `β₂` | proved for SU(2) below `11/25`, for SU(3) below `2/27`, for odd `N ≥ 3` below `1/(9(1 + cos(π/N)))`, for every SU(N) below `1/18`; **open** from there: no transition |
| 3 | from 1 and 2 (for each `β₂`), the gap at every coupling, in every volume | proved |
| 4 | past `β₂` the cost of the box follows the spacing | **open**: scaling |
| 5 | from 1, 2 and 4, a gap in physical units on every large torus | proved |
| 6 | from 5, existence with a mass gap at SU(3) | proved in ym_gap's build, a hypothesis in this one |

The sections below on one doubling, on the action of one box and on the action of one state came first. Each has its own input, and these
two take their place. The three-sphere is the group of a link; it has nothing to do with the root lattice `D₄`.

## Gauge theory

The partition function of SU(2) Yang–Mills on a surface of genus `g`, built on the lattice and taken to the continuum,
has area transform `Γ(s) ζ(2s + 2g − 2)`; **the Riemann hypothesis is a statement about that partition function, at
every genus, and it is proved in that form** (`RH.YangMillsTheta.lattice_yangMills_zeta`,
`riemannHypothesis_iff_genus`, `genus_zeros_on_line`). SU(3) gives the zeta function of `ℚ(√−3)` less `ζ(2s)`
(`mellin_su3Torus_eq`), and one unit of flux of the centre acts at the prime 2 for SU(2) and at the prime 3 for SU(3)
(`mellin_ymTorusTwisted`, `mellin_su3TorusTwisted_eq`).

## The mass gap

Proved: two-dimensional rotors with three or more components have a mass gap at every coupling, with constants that do
not depend on the volume (`RH.RotorGap.rotorGap2D`); four components is SU(2), the principal chiral model. This is the
two-dimensional model with the asymptotic freedom of Yang–Mills. With it, the Lee–Yang theorem for rotors with any
number of components (`RH.RotorLeeYang.leeYangRotors`), and all sixteen statements of D'Ambrosio's paper on it,
arXiv:2612.05780 (`Solution.answer`, `Vendor/Whole/Dec23/RotorLeeYang/LeeYang/Solution.lean`).

On the network of curves it holds at every prime: Ising spins coupled by a Hecke operator have every zero on the
circle at every temperature, given only `m ≥ 0`, `B ≥ 0` and the reciprocity `m_i B_ij = m_j B_ji`
(`RH.HeckeLeeYang.leeYang_circle`), and those are the fields `mass_pos` and `balance` of the family
`RH.FltInputs.ramanujan_every_level` builds on the supersingular curves of every prime level `p`, the step at every
prime `ℓ ≠ p`, the masses one over the widths (`ModularCurve.placeWidthChar`); rotors of every number of components on
any reciprocal Hecke gluing have their zeros on the imaginary axis (`RH.RotorLeeYang.hecke_rotor_zeros'`). At level
167 the weights at the two corners are proved to be `|Aut E|/2` from the automorphism groups of the tori
(`RH.CMTorus.HodgeLocus.corner_weights_aut`).

In four dimensions the Wilson lattice has a transfer operator whose trace powers are the partition function, a gap at
every volume, and a gap uniform in the volume for SU(2) up to `β = 11/25`, for SU(3) below `9/40` and for every SU(N) with `N ≥ 4` below `N²/40`
(`RH.TransferOperator.transfer_spectrum`, `transfer_hasRatio`, `RH.PatchWide.uniformGap_wide`,
`RH.CurvatureGap.gap_ranges`); and the gap at any coupling follows from one inequality between partition
functions on one finite box (`RH.OneBox.uniformGap_of_box`), the same criterion that closes the rotors. The shtuka's
own step has a gap in that same definition at every prime level
(`RH.PictureJoins.brandt_hasRatio_every_level_supplied`).

## A mass gap in four dimensions on an explicit range, and a coarse theory that confines from every coupling

Wilson's SU(2) lattice theory has a gap uniform in the volume for `β ≤ 2/5`, by charging each plaquette as one unit
(`RH.PatchGap.uniformGap_two_fifths`). From any `β`, after enough doublings of the spacing, the blocked theory has the
gap, the area law for the flux and the area law between two static charges (`RH.WeakCoupling.mk_uniformGapW`,
`blocked_flux_area`, `blocked_charges`). Comparing it with Wilson's theory at weak coupling is open.

## The four-dimensional gap on an explicit range, and the weak-coupling gap as one doubling of scale

For SU(2) at `0 ≤ β ≤ 11/25`, SU(3) at `0 ≤ β < 9/40` and every SU(N), `N ≥ 4`, at `0 ≤ β < N²/40` (`RH.CurvatureGap.gap_ranges`, 31 December; before it `3/20` and `1/6`), Wilson's lattice theory in four dimensions has a
mass gap uniform in the volume, and the one-box inequality with it (for `N ≥ 3` first by the centre, below: `RH.SU3Floor.uniformGap_three_twentieths`, `uniformGap_sixth`). The first
proof, by influences, gave `1/14` for every SU(N), and up to `2/5` and `1/14` the correlation of two plaquettes decays at one rate at every side
(`RH.PatchWide.uniformGap_wide`, `uniformGap_two_fifths`, `uniformGap_fourteenth`, `plaquette_decay_two_fifths`, `plaquette_decay`). The one-box
inequality holds up to `1/14`, and up to `11/25` for SU(2) (`smallBox_fourteenth`, `RH.PatchWide.smallBox_wide`; by influences
alone it was `1/8`, `smallBox_two_eighth`). What took the gap of
SU(2) from `1/8` to `2/5` is charging a plaquette as one unit. Its four links pull on each other with no fixed sign.
Charged link by link, at the worst case of each, the method stopped at `1/8`. Averaged over the other links first, a
plaquette of space loses `0.18` and one of time `0.1395`, and the gap needs only `2 · 0.1395 + 4 · 0.18 < 1`
(`loss_space`, `loss_time`, `uniformGapW_of_slabLoss`). What took it from `2/5` to `11/25` is two of the estimates: the second
order of the pull of two links, which acts on other functions than the first and need not be added at its worst (`second_order`), and
the energy of a plaquette function that is not a sum of functions of one link (`energy`). The method ends near `β = 1/2`. The idea, that a term with no sign is averaged before the
diffusion absorbs it, is taken from Alpöge and Buckmaster's Navier–Stokes paper, and none of their code is used. The
criterion holds for every SU(N) and every plaquette weight.

For SU(3) the influences reach further. A plaquette of three colours never turns to `−1`: the farthest it goes, in the trace, is the
centre `ωI`, where `Re tr/3 = −1/2` (`RH.SU3Floor.re_trace_ge`, reached at `plaq_centre`). So Wilson's weight has the floor `e^{−3β/2}`
there, not `e^{−2β}`, the influence of a plaquette is `tanh(3β/4)`, and the gap and the one box hold for SU(3) up to `β = 2/21`
(`uniformGap_su3`, `smallBox_su3`), where they held to `1/14`. For even `N` the centre contains `−1` and the floor gives nothing; there the averaging over the centre, below, does the work.
The same holds for every odd `N`: the trace of SU(N) is at least `−N cos(π/N)`, reached at the centre element at angle `π − π/N`
(`RH.SU3Floor.re_trace_ge_odd`, `plaq_centre_odd`), so the spread of the weight is `1 + cos(π/N)` and the gap holds for
`(1 + cos(π/N)) β ≤ 1/7` (`uniformGap_odd`), the strip for `9 (1 + cos(π/N)) |Re β| < 1` (`noZeros_odd`). At SU(5), where
`cos(π/5) = φ/2`, that is `β ≤ 2/(7(2 + φ)) ≈ 0.0790` (`uniformGap_su5`); as `N` grows the centre comes within `π/N` of `−1` and the
ranges fall back to `1/14` and `1/18`.

For every `N ≥ 3` the centre does more than the floor, even `N` included, where `−1` is central and the floor is exact. Haar measure does not
see the centre, so the tilt of a link by its six plaquettes can be averaged over the `N` centre phases, and its first order cancels because they
add to zero (`RH.SU3Floor.sym_int`, `avg_bounds`). With `∫ |tr g|² = 1` on SU(N) (`trace_moment`) a plaquette moves a link by at most
`β cosh(2β) √(1 + 36β²)/N` (`wilsonN_infl`), about `β/N` where the floor allowed `tanh β`. So the gap and the one box hold for every SU(N)
with `N ≥ 4` up to `β = 1/6` (`uniformGap_sixth`, `smallBox_sixth`) and for SU(3) up to `3/20` (`uniformGap_three_twentieths`). The bound `1/6`
is where `|e^y − 1 − y| ≤ y²` stops, not where the influence does; the strip in the coupling does not move, since its cone charges the sup norm.

On a fixed box the defect tends to 1 as the coupling weakens, and a box that meets the criterion has
`log β ≤ 1000 L₀⁵` (`tendsto_boxDefect`, `log_le_of_small`). The block step of Migdal and Kadanoff is exact in one
direction: moving bonds does not lower the partition function, the decimation is an identity, so the fine lattice's
partition function is at most the coarse lattice's with the blocked weight (`bondMove_le`, `decimation`,
`partW_le_mkStep`). From Wilson's weight at every coupling the flow reaches the range where the gap is proved, so the
blocked theory has a uniform gap with no hypothesis (`mk_reaches`, `mk_uniformGapW`). What is left for Wilson's theory
at weak coupling is one statement about one doubling of scale, `OneStepAbove`, from which the gap follows
(`uniformGap_weak_of_oneStep`). It is not proved.

## A gap at weak coupling, on a small torus with a unit of flux

Put SU(2) on a lattice with two long directions and a small torus of `l × l` sites, with one unit of 't Hooft flux
through the small torus. For every `l` there is a coupling beyond which the transfer operator has a gap, the same for
every long side; and inside each of the two sectors of electric flux along the long side the gap does not close as the
coupling goes to zero: its ratio is `e^{−(log 2)/L₀}` with `L₀` depending on `l` alone
(`RH.TwistedTorus.twisted_torus_gap`, `twisted_torus_uniform`). It is the first gap here at weak coupling in four
dimensions.

The flux turns every colour. Carried round the small torus a colour comes back turned by `i` or by `j`, so none can stand
still: the slowest wave makes half a turn, with an energy of about `π/l` (`bg_gapped`, `Am_wave`). It takes two turns that do not commute, which light
does not have. At weak coupling the box is one over a determinant, exactly in the limit (`box_limit`), the same in both flux
sectors, and that determinant passes the one-box test when the box is long enough (`box_passes`).

The torus is a fixed number of sites, so it shrinks as the coupling goes to zero: this is not the gap of the theory on
all of space, and it says nothing on the continuum. T. Misumi has claimed the
same gap on paper (arXiv:2612.00849); the proof here does not use that paper.

**Those waves are not glueballs.** Every colour changes sign under a flip of the centre round one side of the small torus, so a
state of one wave carries flux round it: it is a line that winds. Two waves carry none exactly when their colours are equal
(`one_wave`, `two_waves`).

**From `l` to `2l`.** A mass fixed in physical units means that the torus `2l` passes the box test at the same length `a` as
the torus `l`, each with one unit of flux (`Step`). Four units are none, so the unit is put back at each doubling. From the
torus of one link, which passes (`start`), these steps up to `l = 2a`, with a last unit of flux that costs at most `1/400`, give
the gap in every volume (`gap_of_doubling`), and in the units of the continuum when `a` is a bounded physical length
(`gap_of_doublingStep`). The steps are proved up to an `l` that grows with the coupling: there is one constant `c`
such that every torus `l ≤ c β^{1/66}` passes, at every length `2ʲ ≥ 64 l²` (`pass_up_to`, `steps_growing`). The constant exists and
is not evaluated. What is open is the later steps, up to `l` of the size of `a` (`LateStep`), and the length `a` is expected to grow
like `e^{cβ}`, far above any power (`gap_of_late_steps`). Light was tested first. Free coloured waves fail the box as soon
as `l ≥ 2a` (`coloured_light`), so with `a` fixed the step is false for SU(2) itself at weak coupling (`step_breaks`), and a
length that serves must grow with `β` (`length_grows`). For light a unit of flux costs the same factor `e^{−π²β}` at every
size (`light_price`).

**With the coupling running.** The same as one step (`RunStep`, open): a box that passes at the coupling `β − b` gives a box twice
as large that passes at `β`. With no fall it is a theorem at every coupling, because doubling a box squares its defect
(`good_double`), and it stays true for a fall of at most `1/(8·10⁶ a⁴)` (`step_explicit`). Up to `β = 2/5` it is proved at one small
`b > 0` for every length (`step_two_fifths`); there all long boxes pass. What is open is a fixed `b > 0` above `2/5`. This one step would give
the lattice theory its gap at every coupling and in every volume (`run_gap`), and a gap in the units of a spacing that falls at that
fixed rate (`run_two`). The spacing of the two-loop running is larger than that by `β^{51/121}`, so no fixed fall gives the units of the
continuum (`RH.YMLight.fixed_rate_unbounded`). The unit of flux is no longer paid apart: some box passes with its flux exactly when the box with no
flux is small (`good_iff_small`). Light was tested first. Free waves never pass, so the step says nothing on them (`never_good`). The
electric flux of compact light, taken as three rotors, does pass at strong coupling and never at weak, so for it the step is
false at every rate (`light_no_run`).

**From the action of one box.** The step at a fixed `b` follows from one inequality (`RH.ActionBound.ActionBound`, open). Take a box at
the edge of passing. Its mean action, doubled, and the mean action of the box twice as long should differ by at most one number `K`,
whatever the size of the box. That difference is the derivative in `β` of what the doubling costs (`hasDerivAt_cost`), and with `K` the
step holds at `b = 1/(2000 K)` (`runStep_of_bound`). For SU(2) one `K` from `β = 2/5` on gives the gap at every coupling
(`gap_of_bound`); for every SU(N) a `K` for each bounded range is enough (`gap_of_local_bound`),
though for `N ≥ 5` simulations show a transition of Wilson's action, where it should fail. On a bounded range the inequality is
the one-box input in other words (`bound_iff`). A coupling with no small box makes the difference exceed every `K` below it
(`no_box_breaks`), so it is also how a phase transition shows on boxes of finite size.

**From the action of one state.** Written over the states of the box, the difference is `2a ∑ (p_i − q_i)(s_0 − s_i)`, where `s_i` is the
mean action of one time step in the state `i` and `p_i`, `q_i` are its weights on the box and on the doubled box (`actDiff_states`). What
is left of the volume is by how much an excited state has less action than the vacuum. That deficit is the rate at which its mass falls
as `β` grows, read off at one coupling (`hasDerivAt_transfer`). So only the lowest excited state matters: if its deficit is at most `R`
times its mass, for SU(2) from `β = 2/5` on and at every large side, the lattice theory has its gap at every coupling (`gap_of_lowest`),
and if `R` is the rate at which the spacing falls, the gap is one in the units of the continuum (`mass_in_units`, `continuum_of_lowest`).
That rate may run with `β`, as the two-loop spacing asks (`twoLoop_of_lowest`).
No box and no doubling is used. The bound itself is open (`RH.StateAction.LowestBound`). Where a gap ends, this deficit passes every
multiple of the mass (`no_gap_breaks`).

## What the one-box inequality is

For every SU(N) and every coupling the free energy for each site exists (`tendsto_freeEnergy`), and the one-box
inequality holds exactly when the finite-size correction to it is below `1/1280` on one torus, exactly when that
correction tends to zero; it is then exponentially small, and the couplings where it holds are an open set
(`smallBox_iff_torusExcess`, `torusExcess_dichotomy`, `isOpen_smallBox`). It is the statement that one box has a hole
of small spin, `(a/M)² < 1/40` (`smallBox_iff_slow_hole`). On a box of fixed size it fails for SU(2) at weak coupling,
because a Polyakov loop keeps a fixed share of the weight in the sectors with electric flux, so the box must grow with
the coupling (`loop_moment_ge`, `fixed_box_fails`, `smallBox_side_unbounded`). The gap itself says that for some
`r < 1` and every large side the form `r²‖T‖²‖u‖² − ‖Tu‖²`, `T` the transfer operator, is negative definite on no
plane, the same form as on the Brandt walk (`uniformGap_iff_no_negPlane`, `hasRatio_iff_foldHorizon`). Eight class
inputs of the Yang–Mills gap programme are equivalent to one statement about the Wilson theory with no lattice classes
in it, `DescentDecay` (`class_inputs_tfae`, `coarseClassInput_iff`). The open part of the chain at SU(N) is one
structure of three inputs, `ChainOpen`; with ym_gap's door, and the target assumed at the simple groups that are not a
full SU(N), it gives OpenAI's existence with a gap (`jointExistenceWithGap_of_chainOpen`).

## The one doubling is no easier than the gap, and in two dimensions it is exact

At one coupling, one doubling with some factor at every step down to strong coupling holds exactly when Wilson's
theory and every blocked theory on the way have a gap uniform in the volume (`clauses_iff_gaps`,
`one_coupling_iff_gaps`). So what `OneStepAbove` and its form `MoveRateAbove` add to the gap is only that one constant
serves every coupling. Up to `β = 2/5` these two hold, with one step (`oneStep_upto_two_fifths`,
`moveRate_upto_two_fifths`). Where the masses of the blocked theories exist, `MoveRateAbove` is a law on them,
`f μ_{i+1} ≤ 2 μ_i`, with factors shared by all couplings (`moveRateAbove_iff_masses`); if the factors may depend on
the coupling it is exactly a lower bound `c 2^{−K}` on Wilson's mass, `K` the number of doublings, together with
positive masses for the blocked theories in between (`ownLaw_iff`). In two dimensions every doubling is exact, with
factor one (`doubling2D_iff`, `chain2D_iff`): there the middle link of a coarse bond lies on two plaquettes, so
integrating it out convolves two weights.

In four dimensions it lies on six, and that is the step bond moving has to restore. Two tools that would close it are
proved not to be enough by themselves: at the uniform end of the path the vacuum pays nothing at first order
(`sum_moveE_one`), and first order with convexity does not bound the ratio, already for two-point kernels
(`first_order_and_convexity_do_not_suffice`). `MoveBoundAbove` asks more, the linear lower bound of the rate at every
point of every path (`moveBoundAbove_iff_pathRate`), and it gives `MoveRateAbove` (`moveRateAbove_of_moveBound`).

## From every coupling the coarse theory confines, so the gap and the area law wait for one comparison

Take Wilson's SU(2) weight at any `β` and double the spacing often enough. After some number of doublings the blocked
theory has a gap uniform in the volume (`mk_uniformGapW`). From some number on, a wrapped plane of electric flux costs
`y^{L²}` on every side `L`, for any `y < 1` chosen beforehand (`blocked_flux_area`), and two static charges a distance
`R` apart average to at most `y^{RL}`, for `R` up to half the side, the area between their lines (`blocked_charges`).
The reason is geometry: blocking flattens the weight, and near a flat weight a pair of charges averages to zero unless
the marked faces contain a surface that spans the two lines. Such a surface exists by the duality of the lattice's
code, has at least that area, and there are few of them (`exists_span`, `area_le_card`, `sum_spanSheets_le`). So this
is the strong-coupling end, reached from every coupling, and **it is not Wilson's theory at weak coupling**. Of the
way back this much is known.

The signs of the centre go through the block step exactly (`decimation_sign`), and Wilson's partition function is at
most the blocked one, with the flux and without it (`wordZ_le_mkIter`, `wilson_le_mkIter`); but the weight of the flux
is the ratio of the two, and two bounds from above do not bound a ratio. The gap asks for the same thing in the
spectrum: `doubled_gap` gives one gap on all the sides `2^K m` at every `β` from one inequality at each doubling, that
moving the bonds back costs a state at the threshold at least what it costs the vacuum, less a set margin
(`MoveBound`, open).

## At every electric coupling there is a gap, if the magnetic one is small

Give the plaquettes between time slices and those inside a slice two couplings, `β` and `s`. For every SU(N) and every
`β ≥ 0` the four-dimensional step has the ratio `1 − e^{−4β}/2` at every side whenever `512 s ≤ e^{−4β}`
(`wilsonSplit_hasRatio`). Wilson's theory is `s = β`. Along the path from one to the other the gap survives if no
state at the threshold has magnetic energy below the vacuum's by more than a set margin (`uniformGap_of_magnetic`).
That inequality is open (`MagneticBound`).

## The primes sample Wilson's one-link law

Each wave of the billiard has a Langlands parameter on constantterm/gln's group, and its Frobenius element at `p` is the class of an `SU(2)`
link with trace `a_p = λ_p/√p`. Weighting the primes by Wilson's `e^{β a_p}` and by `p^{−σ}`, the average of `f(θ_p)` tends as `σ → 1⁺` to the
one-plaquette integral `∫ f e^{β Re tr U} dU / Z` on Haar measure, at every coupling (`RH.GLnGalois.wilson_of_wave`, `haar_of_wave`); the
decay ratio `W_k(β)`, Migdal's coefficients of the 2D lattice torus and the class model's Wilson loops are such limits of Hecke sums
(`decayRatio_of_wave`, `migdal_of_wave`, `area_law_of_wave`). Every wave gives the same limit. For `SU(N)` the symmetric powers reach only the
principal `SU(2)` (`principal_of_wave`). It rests on three named statements of that repository, and says nothing about the gap.

`SU(3)` is not reached this way, since symmetric powers and products of waves are images of `SU(2) × ⋯ × SU(2)`. It has a form of its own.
On the definite unitary group `U3` over `ℚ(√−7)` at level one there are two lattice classes: `O_E³`, and the lattice of the Jacobian of
Klein's quartic, whose stabiliser `±PSL2(𝔽7)` holds the curve's 168 symmetries. Loeffler's weight-`(3,3)` eigenform there is neither
induced nor self-dual up to a twist. Its normalised Frobenius class at a prime above 2 is an element of `SU(3)` with trace `(−7 + √−259)/16`,
and every such class has determinant 1 (joins record §356). That these classes sample Haar measure on `SU(3)`
is not proved. Stated as a named hypothesis, it makes them sample the one-plaquette law of the tree's `SU(3)` lattice theory, the weight
whose gap is proved for `β < 9/40`. The plaquette energy `⟨1 − Re tr U/3⟩_β` is then the limit, over the split primes, of
`Σ_p (1 − Re(t_p/p)/3) e^{−β(1 − Re(t_p/p)/3)} p^{−σ} / Σ_p e^{−β(1 − Re(t_p/p)/3)} p^{−σ}`, with `t_p` the form's Hecke eigenvalues
(`RH.LoefflerSU3.wilson_of_loeffler`, `energy_of_loeffler`).

## A prime is a plaquette of SU(2), in two dimensions (join 692, 2026-12-31)

`RH.PrimePlaquette` (`Vendor/Whole/Dec31/PrimePlaquette/`), no hypothesis, standard axioms. Weight a plaquette by `1/det(1 − r u)`, `r = q^(−1/2)`, the local factor of the prime `q` read on a turn `u` of SU(2): its ratio in spin `k/2` is `r^k/(k + 1)`
(`returnLaw_ratio`), and its loops obey the area law with tension `k·½log q + log(k + 1)` (`return_tension`). The weight `(1 − r²)/det(1 − r u)²` has ratio `r^k` (`exactLaw_ratio`) and glues exactly (`exact_glue`): `n + 1` plaquettes at the prime are
one at its `(n + 1)`-st return, in every spin (`returns_are_area`), and the tension is `½log q` for each half unit of spin, with no coupling matched (`exact_tension`). The prime's weight is the mean of the exact ones over `r s`, `0 ≤ s ≤ 1`
(`return_is_mean_of_exact`). The angle law of the network of degree `q + 1` is half the prime's law and half its flip by the centre (`network_is_even_half`), which is why the network's loops of spin ½ vanish. Against Wilson's weight at the matched
coupling the exact tension at spin ½ is larger by `log 2 − log(1 + 1/q)` (`wilson_against_exact`).

The average over SU(2) at a prime is OpenAI's reading (December 2026); the rest is proved here. In two dimensions plaquettes are independent, and that is what is used: nothing here bears on the gap in four.
[The page, live](https://latticedefect.github.io/unified-field-lean/plaquette.html).

## A gauge theory in four dimensions whose plaquette weight is a Hecke step, with a mass gap

Take SU(2) on the four-dimensional lattice and, in place of Wilson's weight, let each plaquette take `k` steps of the
Hurwitz quaternions of norm `p`, each averaged over its conjugacy class. In two dimensions the Wilson loop of spin
`n/2` around `A` plaquettes is the `A`-th power of a Hecke eigenvalue sum, the loops of half-integer spin vanish, and
every loop obeys an area law at every odd prime (`hurwitz_loop_odd`, `hurwitz_loop_gap`). The partition function of a
torus is `1 + Σ_n (Σ_i a_i(p)/((p + 1)√pⁿ(n + 1)))^k`, the Hecke eigenvalues of level 2 with no hypothesis
(`hurwitz_torus`). For every odd prime there is a number of steps from which the four-dimensional theory has a mass
gap uniform in the volume, with no hypothesis, and under Ramanujan's bound ten steps serve every prime from 20000 on
(`hurwitz_fourD_gap`, `hurwitz_fourD_gap_ramanujan`). The gap comes from the influence of one plaquette on its
fourteen neighbours: a weight whose influence is below `1/14` has a uniform gap (`uniformGapW_of_infl`,
`uniformGapW_of_coef`).

This is the strong-coupling end, as the files say; Wilson's weight at weak coupling is the open case. What the
four-dimensional gap does not use is the arithmetic: three independent checks found that the same theorem holds for
the steps of any non-central element of SU(2), because it needs only a weight that is nearly constant. The Hecke
eigenvalues are the character coefficients of the weight. They are in the two-dimensional loops and torus, and in four
dimensions in one family of loops: round a `T × 1` rectangle the Wilson loop of spin `n/2` is `κ_n(p)^{kT}` up to an
error that does not depend on the side (`hurwitz_loop_fourD`, `hurwitz_tension`). For an even number of steps, at
least 8, the transfer operator is positive, so the gap is the gap of a Hamiltonian (`transferW_dens_nonneg`). The
eigenvalue is read off because it was put into the weight; the same loop theorem holds for any non-central element
(`one_point_tension`).

## Confinement at strong coupling is a statement about an error-correcting code

For every SU(N) on the four-dimensional lattice, at strong coupling, the Wilson loop of an `R × T` rectangle is at
most `(N² + 1)(1152 ε)^{RT}`, `ε = 1 − e^{−2β}`: an area law (`wilson_area_strong_su`). The proof is the lattice's own
code. A set of marked faces can either be undone by signs on the links, or it contains an odd sheet, a closed surface
that crosses the seam of the twist an odd number of times. Such a sheet has at least `L²` faces, and there are at most
576 choices for each face, so the weight of the states with flux is at most `½ (2304 β)^{L²}`, uniformly in the volume
(`sq_le_weight`, `word_deficit_area`, `vortexArea_box`). The gauge group supplies only its centre. At the coupling
matched to a prime `q ≥ 4·10⁸` the base is 9500 times the step's ratio `2√q/(q + 1)` (`wilson_area_matched`), and the
two sectors, with flux and without, are a hole whose inner horizon is the flux (`sheet_hole`). Where the one-box
inequality holds the loops fall exponentially in the side (`wilson_of_smallBox`), the electric flux of a central sign
falls with the area of the twist plane on slabs twice as thick as that box (`flux_slab_of_smallBox`), and slice
observables cluster exponentially in time on the periodic lattice, uniformly in the side (`torus_cluster`). Weak
coupling is not reached: there the weight of a marked face tends to one.

For the centre ℤ₂ the strong-coupling expansion is exact, and its dual is the weak side. The lattice's code of closed faces is the dual code of the ℤ₂ gauge fluxes (`RH.FabricDuality.mem_faceCode_iff_incid`). So by MacWilliams, proved for every binary code (`RH.ThroatLattice.macwilliams`), the ℤ₂ gauge theory with face weights `e^{±β}` is `2^{links} cosh(β)^{faces}` times the sum over closed surfaces of `tanh(β)^{area}` (`gauge_tanh`). Every closed surface is once a word of cubes plus a combination of the six wrapped planes, and the cubes are the dual lattice's links. So the closed surfaces are the dual theory's flux sums over 't Hooft's six twists, at the dual coupling `e^{−2β*} = tanh β`: Wegner's duality on the torus (`wegner`). The coupling equals its dual at `β = ½ log(1 + √2)` (`self_dual_coupling`). That is the fixed point `√2 − 1` of the map `(1 − r)/(1 + r)` that the `S` law of `θ₃` puts on one cell of the throat (`RH.ThroatLattice.kramers_wannier`). SU(2) has no such duality.

SU(2) has its own duality, between electric and magnetic flux ('t Hooft). Twist the torus by a class `n` of `H²(T⁴; ℤ₂) = ℤ₂⁶`, split into the magnetic part `m_s` (the three space planes) and the temporal part `m_t`. Then `∑_{m_t} (−1)^{k·m_t} Z[m_s, m_t]` is eight times the trace of `T^L` on the states of electric flux `k` of the transfer operator whose slices carry `m_s` (`RH.CentreDuality.ze_eq_leaf`). That operator is positive, because the magnetic twist enters only as `e^{−β/2 · S₃}` on each side, so the sum is `≥ 0` at every `β ≥ 0` and `L ≥ 2`, with any axis taken as time. This is Tom's thm:duality, which Seth's `YMCentre.Twist` had as a hypothesis (`duality`, `dualityAll`). In the character expansion the same 64 numbers are the Fourier transform of `ℤ₂⁶` applied to the patterns' wrapped flux, their class in `faceCode / cubes` (`twisted_flux`, `sector_flux`), the transform that gives Wegner above. The electric flux is the temporal wrapped flux, and a magnetic twist is a sign on the spatial wrapped flux. The signed sums are nonnegative (`flux_sector_nonneg`), which the expansion does not show by itself. The positivity on all six directions at once (`DZ ≥ 0`), which Tom's lock needs, is not implied and is open.

The duality orders the twists by their cost. The cup square `q` (ym_gap's 't Hooft form, `RH.TwinObjects.kappa_eq_q`) splits the 63 nonzero classes into 35 soft and 28 hard. With the symmetry of the axes, the duality gives that the hard classes weigh no more than the soft ones on average, `Z̄_hard ≤ Z̄_soft`, at every coupling (`RH.CentreDuality.twisted_hard_le_soft`); the two are equal at `β = 0`. Read in a row of fixed magnetic twist, the cup square is the electric flux `m̃_s`, so summing all 64 twists with the sign `(−1)^q` picks one electric sector in each row and is `≥ 0` (`witten`, `witten_nonneg`). That sign is what a 2π turn of the θ angle puts on a twist; this reading is Witten's effect and is not proved here.

## Wilson loops are bounded by Penrose mining

At every coupling, for a gauge group whose centre contains `−1` (SU(N) with `N` even), on a lattice of even side `l`
the Wilson loop of an `R × T` rectangle, `R` and `T` being `l` over powers of 2, is at most an explicit prefactor
times the power `RT/l²` of the share of a black hole's mass that the Penrose process can extract
(`RH.PenroseProcess.wilson_le_mined'`). Confinement would need that share to be exponentially small in `l²`, which is
open.

## The area law, and the Penrose process

The Wilson loops of a class law on SU(2) obey an area law (`RH.WilsonLoops.wilson_area_law`), and at the coupling
matched to a prime the string tension is `log((q + 1)/(2√q))`, the trivial eigenvalue over Ramanujan's bound. In two
dimensions the cost of a centre twist falls with the area at that tension
(`RH.PenroseProcess.torus_stiffness_le_tension`). In four dimensions, at every coupling, for a gauge group whose
centre contains `−1`, a Wilson loop with one side along time, its sides those of the lattice over powers of 2, is
bounded up to an explicit prefactor by a power of one number, the stiffness of a time sheet, and that number is the
share of a black hole's mass that the Penrose process can mine (`RH.PenroseProcess.wilson_le_mined'`, on the
Tomboulis–Yaffe inequality, proved here on the lattice of OpenAI's statement).

## The gap of the 4D lattice is one box condensing at its own temperature

The one input of the uniform gap, `RH.OneBox.SmallBox N β`, is up to constants the statement that one box puts almost
all of its thermal weight at the period `L₀` on one state, a condensate, and no longer sees the centre flips through
its three planes: the electric flux weight is one eighth of the sum of `1 − Z_g/Z` over the seven flips
(`RH.Condensation.fluxFrac3_eq_seen`), a condensate of fraction `1 − ε` makes the defect at most `2ε` and a defect `u`
forces a condensate of fraction `1 − u` (`defect_le_of_condensed`, `condensed_of_defect`), so
`uniformGap_of_condensed` and its converse `condensed_of_smallBox`. A restatement of the open input, not a weaker one;
a box of fixed side keeps seeing the flips at weak coupling (`fixed_box_fails`), so the box must grow.

## Blocking keeps the box condensed, in purity; exactly so in two dimensions

The one-step hypothesis restated in the box's own terms: `RH.BoxPurity.PurityStep ω ω' C n₀` asks that the fine
theory's box `2m + 2` be at most `C` times as impure as the blocked theory's box `m + 1`. A chain of such steps from
Wilson's weight at `β` to a flat weight gives `SmallBox N β` and the gap, with constants that may be anything finite
and may depend on `β` (`smallBox_of_purityChain`, `uniformGap_of_purityChain`); along the Migdal–Kadanoff flow the
hypothesis is `MKPurity hβ` (`uniformGap_of_mkPurity`). In two dimensions two steps of `ω` are one step of the blocked
weight, so the 2D box defect of `ω` at `2p` equals that of `dec2 ω` at `p` (`purityStep2D`): the step with `C = 1`.
What is asked in four dimensions is no loss of exponent per step: blocking may not raise the mass in physical units.
Open.

## The box defect computed exactly on the primes

The box defect is `1 − e^{−D}`, `D = 2 log Z(L₀, 2L₀, 2L₀, 2L₀) − log Z(2L₀, …)`, the doubling defect of the slice's
transfer spectrum (`RH.DensityFabric.boxDefect_eq_exp`). Two systems where it is known exactly. One prime's Bose mode
(transfer operator `p^{−N}`, `spectral_bose`) has box defect `2p^{−t}/(1 + p^{−t})` at the period `t`, which is
`1 − tanh(σ log p)` at `t = 2σ`, the defect of a prime's density (`boseBox_defect_tanh`); it passes `< 1/80` exactly when
`p^t > 159` (`bose_smallBox_iff`), and the rate `−log(80u)/t` of `transfer_hasRatio_of_box` tends to its gap `log p`
(`bose_box_rate_tendsto`): the criterion is sharp here. The primon gas in a box, `ζ(s·tabc)`, satisfies the four axioms
of `RH.OneBox.Box` for `s > 1` (`box_primonBox`, `primonBox_purity_cube`), with box defect `1 − ∏_p tanh(4sL₀⁴ log p)`
(`primonBox_defect_prod`). Its gap grows with the slice, so it is a test of the criterion, not a model of Yang–Mills.
On the prime's mode the condensate of `RH.Condensation.Condensed` is the empty state, of fraction `c = 1 − p^{−t}`
(`RH.DensityFabric.bose_condensed`); the box defect is `2(1 − c)/(2 − c)` exactly (`boxDefect_condFrac`), so the factor `2` of
`defect_le_of_condensed` is attained in the limit (`tree_bound`, `defect_ratio_tendsto`).

## The big table and the small table are one box, up to the heat of the step

In four dimensions, after bond moving, the box of side `2L₀` with a weight `ω` has exactly the partition function and
the defect of the box of side `L₀` with the blocked weight `mkStep ω` (`RH.SameTable.moved_eq`, `movedDef_eq`, from
the tree's `decimation`; the box `2t × 2a × 2b × 2c` is the small box with every link cut in two, `fine_eq`). The true
big box differs by the free energy bond moving gives up, `loss ≥ 0`, and
`1 − defB ω (2L₀) = e^{−(loss(2L₀) − 2 loss(L₀))}(1 − defB (mkStep ω) L₀)` (`fine_defect`): heat additive in the
period cancels from the defect (`sameTable_iff`, `purer_iff`). The flow from Wilson's weight reaches a weight within
`e₀` of the constant, whose box is pure to `1536 e₀ < 1/80` (`exists_entry`, `defB_le_of_near`), so the gap of the 4D
`SU(2)` lattice at `β` follows from `K` inequalities between explicit finite-dimensional integrals, one per blocking
step (`uniformGap_of_purer`, `uniformGap_of_heat`), and the box that condenses is the one at the temperature
`1/2^{K+1}` of the crossover (`condenses_at_entry`). Open: those inequalities, which are ym_gap's `CompressionAt` for
this weight; its `D_sandwich_sharp` shows two-sided bond-moving bounds cannot give them. With the centre's signs the same holds on the box (join 516, `RH.TwistBondMove`). If the sixteen
corner translates of a fine pattern of signs all block to one coarse pattern, the fine lattice is at most the coarse one with the blocked weight
(`partS_le_of_coarse`), so a twisted big box is at most the twisted small box, `boxWTw ω q (dblT τ) (2t) (2a) (2b) (2c) ≤ boxWTw (mkStep ω) q τ t a b c`
(`twisted_big_le_small`); the step maps a twist to itself only for no twist and for 't Hooft's twist at the place `(0, 0)` (`dblT_eq_self_iff`,
`hooft_big_le_small`). Both bounds go the same way, so they do not bound the ratio of the twisted to the plain box: the big box's ratio is at least the small
box's exactly when the twisted box gives up no more heat than the plain one, `twLoss ≤ loss` (`twRatio_step`, `twRatio_ge_iff`), and that reverse comparison
on the flux sector is open. At Wilson's weight the twisted box is the tree's own twisted trace, on every box and for every plane
through time, and `seamZ` on the cube (join 519, `RH.TwistJoin.boxWTw_wilson`, `boxWTw_wilson_cube`). Split into its sectors, bond moving lowers the no-flux
sector from the big box to the small one with no hypothesis (`noFluxW_big_le_small`, `noFluxZ_big_le_small`), and on the flux sector the inequality is exactly
the heat inequality: it holds iff the twisted box gives up no more than the plain box (`fluxW_big_le_small_iff`), iff the flux fraction of Wilson's theory at
period `2L₀` is at most that of the blocked weight at `L₀` (`fluxFrac_step_iff`). Twists in several planes (FluxThree's eight sectors) are not joined. The heat inequality is the twist raising the mean action: `d/dβ log(Z_s/Z) = meanAct − meanSig`, so the
twisted ratio falls with `β`, and the flux fraction rises, exactly when the twist raises the mean action (join 530, `RH.TwistAction.hasDerivAt_log_twR`,
`twRatio_anti_iff`, `fluxFrac_mono_iff`). On the 2D SU(2) torus it is proved: the twisted over the plain partition function is monotone in the area on
`(0, ∞)`, so the twisted ratio falls as `β` grows (`RH.TwistAction2D.twistRatio_mono`, `fluxFrac_anti`, `deficit_anti`), by a geometric tail at large area
and the theta transformation at small area, not term by term (the coefficient of `e^{−13t}` is `−5`); the margin comes from SU(2) having no `n = 0` term.
In 4D the inequality is open: it needs a Ginibre-type inequality for SU(2). The Hopf fibres do not give one directly: writing SU(2) as the join of two linked circles
(`RH.FibreGinibre.exists_tor`, `tor_torus`), two links decouple with nonnegative coefficients (`re_trace_pair`), but the plaquette is a frustrated abelian system,
sixteen characters with two negative coefficients, the frustrating sign being `j² = −1`, the centre (`re_trace_plaq`, `off_sq`, `tor_centre`), and no origin of the
fibres makes the conditioned plaquette ferromagnetic (`no_ferro_shift`); aligned, it is U(1) Wilson (`re_trace_plaq_aligned`).

## A twist on the wall of a block loses a fixed amount at each of the first `½ log₂ β` doublings, and light does not lose it

On the full four-dimensional SU(2) lattice take the flux through a big plaquette and carry its colour round the block,
along the wall or through the middle. For light the two ways agree. For SU(2) they differ, and when the middle is
averaged away the twist loses at least `M²/(9/2 + 6/β)`, `M` the mean of the big plaquette, at every doubling and with
one twist for all of them (`one_twist`): at least `1/5` at the fourth doubling for every `β ≥ 650000` (`slip_fourth`).
The twist of Wilson's own action along the wall loses at least `5` for each block there (`wall_fourth`), but light
shares that. The range is about `½ log₂ β` doublings, from a mean plaquette of at least `1 − (12 + log β)/β`
(`mean_sharp`); a gap at weak coupling asks for of the size `β` of them, and that is open.

## The curvature of SU(2) takes a fixed bite out of the coupling each time the lattice is unfolded, and light has none

Under Migdal and Kadanoff's step the coupling `K` goes to at most `K − K/(4(K + 2))`, a quarter of a unit at weak
coupling (`peak_step_sharp`), so from `β ≥ 1` at most `4β + 8 log β + 36` steps reach the region where the gap is
proved (`steps_sharp`); the bound had been exponential in `β`, and followed numerically the step takes about `4β − 1`.
On a flat line the same step gives the coupling back exactly (`light_stays`). The step is exact in two dimensions and
an approximation in four, and its comparison with the true lattice at weak coupling is open.

## The gluons' defect has a place on the amplituhedron's cell

Two charges and the pair they exchange are a point of `Gr(2, 4)`, at `x` between 0 and 1. In the amplituhedron's
theory the sum over what goes round is `(x + (1 − x))⁴ = 1`; gluons alone fall short by `x(1 − x)(4 − 2x(1 − x))`,
zero exactly on the boundary (`disagree_cell`, `defect_zero_iff`). Against the cell's form `dx/(x(1 − x))` that is
`4 − 2x(1 − x)`, the defect less the screening, at least eight to one at every point (`defect_wins`). Its integral is
`11/3`, and the lattice's slope is that times `C/8π²` (`slope_from_cell`). That this sum is the one-loop running is
physics, not Lean. The defect is the chance that four copies of the exchange do not agree, glued cells add theirs in
the exponent, also when the lattice's rule binds them at every link (`shared_in_four_dims`), and the defect in the gap
criterion is the same chance for two copies of a box (`box_copies`).

## Light may be turned by any angle, the gluons of SU(2) only by a half turn

Turn a sheet of links across OpenAI's lattice by one element of the gauge group. For U(1) the energy of every field
stays the same at any angle (`light_free`); for SU(2) only for `1` and `−1` (`su2_free_iff`), and at an angle `θ`
between there is a field of energy zero on which it costs `2 sin² θ` for each link of the sheet (`su2_angle_cost`).
For any closed group a turn is free exactly when it commutes with the group (`free_iff`). This is a difference between
light and gluons, not a gap.

## Colour carried on the fine links is lost after a length of about `β`, along one line or averaged over many

In Wilson's SU(2) state on the four-dimensional lattice, at every coupling and every size, a loop with a straight
stretch of `n` links has `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`, and so has every average of such loops (`straight_loop`,
`mixed_loops`). So the floors proved for the twist above add up, over all doublings, to at most about `(2/9) log₂ β`
(`thin_floors`). Past that the links have to be averaged and made rotations again at each scale. The gap at weak
coupling stays open.

## The gap as an angle, and a quark's pair

A hole that is not extremal is off by an angle: its horizons are `a e^{±off}`, their distance is `2a sinh off`, and
that is the Wick angle of the step (`RH.DefectClimb.horizons_exp`, `defect_eq`, `defect_wickAngle`). Matter is the
same equation at a real angle, and the gap between the two is `4(M − a)` (`horizons_wick`, `gap_defect`). Gluing
doubles the angle; the extremal hole alone stays, and any other passes every size (`climb`, `stays_iff`). The glue
field does the same if its one step holds, a named hypothesis that is open at weak coupling (`glue_climb`, from
`OneStepAbove`). The angle a small hole starts with is a temperature, and it is the ratio of the two ends of the
scale: with the mass at the strong end bounded, the floor under Wilson's mass is exactly a first angle `c/2^K`, `K`
the number of doublings (`first_temperature`, `floor_iff_temperature`). The electric flux of a box is such a hole.

In a box of fixed side its angle is below 1 at weak coupling (`weak_box_angle`); in a box that is nearly pure it is at
least `3/2`, and from there `n` doublings of the period give at least `2^n` (`pure_box_angle`, `pure_box_climbs`); as
a bound on the two sectors this has no hypothesis for `β ≤ 1/14` (`climbs_of_smallBox`). In the language of codes one
more bit adds an angle and a word twice as long doubles it (`bit_adds`, `word_doubles`); and a word contracts by one
factor for every coupling over the glued block, while the product of the factors of its single steps tends to 1, which
is no contraction (`block_contracts`, `steps_tendsto`). Each blocking step lowers `log Z`. A big box and the small box
it is blocked to differ, for the flux, by one number, the excess: how much more `log Z` falls with a plane of signs
than without (`twist_step`). The small end is confined at every coupling (`small_box_twist`), so the flux's angle
passes 1 on the big box if that excess is at most `¼` in all (`flux_passes_of_heat`); at weak coupling this bound is
open.

What is proved at every coupling, with no hypothesis, is that one step of time contracts the flux by `tanh` of `β`
times the area across it, whatever its length: `fluxZ ≤ tanh(β b c)^t · noFluxZ` (`flux_le_tanh`). So on a slab of
fixed thickness `ℓ` the flux is confined from a side `2e^{2βℓ²}` on (`slab_passes`), a length exponential in `β`. That
pays for the flip at the worst configuration. A low-lying state sees only nearly flat slices, and there the flip can
be done as a slow turn: for `SU(2)` on a fixed cross-section the exponent falls from a multiple of `β` to one of
`(1 + log β) β^{3/4}` (`flux_typical`, `exponent_down`), again with no hypothesis. On a cube of side `L` the energy of
the flux is at most the smaller of `2βL²` and `L⁴(72 + 6 log β)` (`cube_energy_min`). Both grow with the side and are
not enough, and the argument would serve `U(1)` too, which has no gap at weak coupling, so it is not a route to one.
The one-box criterion itself can be read on two cubes (`smallBox_iff_cubeDefect`), the only lattices of OpenAI's exact
blocking.

That blocking tunes the coupling of each volume by itself, and a second volume turns out not to be needed: a torus of
side `L` has a gap as soon as two opposite time slices of that same torus, at its own coupling, are within `ε < 1/4`
of independent (`RH.OwnTorus.own_torus_gap`), the condition is necessary up to a square root (`dep_le_purity`), and it
passes down a chain of exact blockings with an error for each step (`gap_from_bottom`). OpenAI's estimates do not
bound those errors: they control what the blocking reads and say nothing of what it misses
(`tilts_nearly_independent`, `hidden_same_eff`). Where time does not end the errors need not be added at all: the gap
is the rate of the blocked field or the least energy of the states it does not see, whichever is less, however many
the levels (`visible_or_fast`, `ladder`). That energy, and the rate at the bottom, are open at weak coupling. Counted
without waves, a state of a time slice is a set of links that carry spin, and Gauss's law closes them into orbits.

For the part of a time step that turns the links the masses are then exact, at every coupling and every side of at
least 4: the lightest state is the plaquette, four links of spin `½` (`RH.PrimeOrbits.first_orbit`), every simple
closed orbit weighs its length (`steps_loop`), and a twist weighs the side of the torus (`first_twist`). In the full
step every excited state still pays that much (`excited_le`), but the vacuum pays an amount that grows with the
volume, and the gap is at least the difference (`mass_ge`). That share has to be paid on one box only
(`RH.ClosedLine.FullStep.ratio_of_one_box`): at strong coupling, with every plaquette in and in every large volume at
once, the lightest glueball weighs four links (`mass_four_links`). The same holds for SU(3), and with the same
constants for every number of colours from three on, a link carrying a quark (`RH.ColourOrbits.mass_su3`): four is the
shortest closed path of the lattice, and the group gives only the weight of one link and what a twist is.

The twist climbs for every number of colours: doubling both sides of its plane takes the share of the states that the
centre turns to the fourth power (`RH.ColourClimb.charged_climbs`), and at strong coupling, on a slice of fixed
thickness, such a state weighs at least one quark link for each unit of the side (`twist_grows`). The glueball closes
and weighs four links; the twist cannot close and grows. It grows by no more than that link: on every slice there is a
string that weighs at most `E + 10β` for each unit of length, `E` the cost of a quark on one link (`string_above`,
`N ≥ 3`, `β ≤ 1/2`), so at strong coupling and fixed thickness the tension is one quark link from both sides
(`string_tension`). Nor does it fall when the slice gets thicker: the area law of the full lattice, for the whole
centre of `SU(N)` (`charged_sheets`), gives a string at least `log(1/(1152β))` for each unit of length, less `log 2`
in all on every cube of side six or more, for `β ≤ 1/2500` (`string_cube`), and one quark link from both sides on
every thickness at strong coupling (`tension_every_thickness`).

And this holds for every number of colours at once: for `β ≤ 1/250`, on every slice `a × b × c` and for every `N ≥ 3`,
the lightest string weighs between `E − log 120` and `E + 10β` for each unit of length (`string_two_sides`,
`tension_all_N`). The thickness is paid once, where the seam begins and ends in time, and the length in every step.
Give such an orbit a tension `σ` and let it breathe: a circle's mass squared goes up by `8πσ` with every breath, in
every spin and dimension (`RH.ClosedLine.breathing`). In lattice tables of the glueballs the step is near that, short
by about 6 per cent, in most channels; the lattice's orbits have a tension at every coupling as long as only the links
turn, the string tension of the planar Wilson loop, which at a prime's bridge coupling is the turning of the inner
horizon of its hole (`orbit_sweeps`, `orbit_inner_horizon`); that it lasts at weak coupling with the plaquettes of
space in is not proved. The running of the strong force is then a running of holes, one `q` for each scale
(`eff_hole`, `eff_runs`).

In the thesis's Ricci flow on the fifteen classes at 167, whose surgery is computed and not in Lean, the golden pair
passes the cut unchanged and is carried by the one edge that pinches inside (`RH.ClosedLine.Surgery.golden_survives`,
`golden_is_the_edge`). Let one closed orbit carry every spin and it is the torus it sweeps, and over all areas a
product over the primes, a prime `p` being a link with `p` spin states (`orbit_is_torus`, `primon`): the primes pile
up at `s = ½`, and the flip of the centre stops it (`pile_up`, `twist_stops`). Read one step of time as a Hecke
operator and each state is a hole: the vacuum's has two horizons, a single link is exactly extremal, and every state
of the glue above the vacuum is past extremal, at every coupling and every side of at least 4, as long as only the
links turn (`RH.ClosedLine.Overspin.glue_overspins`), by its mass less the tension of one link (`overspin`); with the
plaquettes of space in, at strong coupling too (`FullStep.glue_past`), and at any coupling the lattice's gap is one
`q > 1` at which every large volume is past extremal (`uniformGap_iff_past`).

And at a fixed side it is false that the angle has passed 1 when `β` is large (`fixed_side_fails`). For quantum
gravity at one point of space the same angle passes every number, with no hypothesis (`table_passes`): its table does
not grow. There a closed path of the billiard is itself a hole, of angle half its length, and running it twice is a
gluing (`path_weight`, `three_is_glued`). On the tree's lattice a quark now has its operator and, for every
configuration of links, its propagator (`RH.QuarkPair.dirac_invertible`); the way back is the mirror of the way there,
so a quark and antiquark of the pion's kind have a signal that is a sum of squares, at least as large as any other
pair's after every average over the links (`pion_dominates_average`), and its sum over the lattice is at most the
condensate over the quark's mass (`pion_sum_le`), with equality without Wilson's term (`pion_sum_rule`). No mass of a
pion follows from this: that needs the condensate and the decay with distance, which are not proved.

## In two dimensions the flux sector of the torus is the torus at four times the area

For SU(2) on a torus of area `t`, half the difference with and without one unit of 't Hooft flux is `e^{−3t}` times
the partition function at area `4t` (`torus_flux_eq`); in the sum `Σ e^{−n²t}` the even `n` are the half-integer
spins. So the vortex deficit is `heatTrace(4t)/heatTrace(t)`, between `e^{−3t}/Z(t)` and `e^{−3t}/(1 + e^{−3t})` at
every area, the rate 3 being the first Casimir (`torus_deficit_eq`, `le_torus_deficit`, `torus_deficit_le_half`), and
the flux sector's area transform is `4^{−s} Γ(s) ζ(2s)` (`mellin_flux`). The lattice's own area law has this rate in
the continuum limit and a prefactor that grows without bound (`tendsto_stiffness`, `lattice_bound_large`), so in the
limit the continuum bound replaces it. On the 4D box the defect is at least twice the flux weight times the no-flux
weight (`two_fluxFrac_le_boxDefect`, `boxDefect_bracket`).

At a supersingular prime the CM unit and Frobenius, `ι² = −1`, `π² = −p`, `πι = −ιπ`, give a centre-vortex pair in
SU(2) (`su2_pair_of_anticomm`, `frobenius_vortex`; the statement asserts the relations, not that `π` is Frobenius).
The cost of a twist splits exactly over the scales of a block flow, each scale's drop bounded below by any trial
function (`cost_split`, `trial_le_drop`). At the first scale, one link, the drop is computed. Two plaquettes glued
along a link lose, when the link is integrated, between `2m²` and `6m − 4m²` of the twist's variance, `m` the mean
plaquette, so for SU(2) the drop tends to `2` as `β → ∞`; for U(1) it is at most `64/β` (`two_mul_sq_le_gluedDrop`,
`gluedDrop_le`, `tendsto_gluedDrop`). Each doubling of a row of plaquettes loses at least `2 · 4ⁿ · m^(2ⁿ⁺¹)`
(`rowDrop_ge`), and the `2(d − 1)` plaquettes on one link of a `d`-dimensional lattice lose `2/(d − 1)` in the limit,
`2/3` in four dimensions and at least `1/2` there from `β = 3`, against `0` for U(1) in every dimension
(`tendsto_starDrop_dim`, `tendsto_linkDrop4`, `half_le_linkDrop4`).

Integrating the shared link conjugates one plaquette by the other, so the trial function vanishes when the plaquettes
commute: the drop is what a non-abelian group keeps at weak coupling, and U(1), whose four-dimensional theory has
massless photons, cannot. With every plaquette of the four-dimensional lattice in the weight the drop at one link is
still at least `m³/(36 + 27m + 6m/β)`, where now `m ≥ 1 − 8/√β` on every lattice, so it is at least `1/400` for
`β ≥ 256` on every side `L ≥ 2`: a floor that depends neither on the size of the lattice nor on how weak the coupling
is (`linkDrop_ge`, `meanPlaquette_ge`, `linkDrop_pos_uniform`). The block is where the twist has to be chosen. Written
in one fixed colour, as ym_gap's `unitTwist` is, a twist averages to zero on every plaquette whose corner is off the
coarse lattice, because the frame there can be turned unseen, so the doubling from `2ᵏ` to `2ᵏ⁺¹` drops it by at most
`(βA)²/16ᵏ` for a fixed total twist `A`, on every lattice (`condExp_plaquette_zero`, `flat_drop_unit_flux`): for that
twist `ShellDropAt` is the wrong question.

A coarse plaquette is seen with nothing lost (`carried_seen`), so the question is a drop at every scale for a twist
carried to the coarse lattice or put on the walls of the block. Such a drop is proved at every doubling, with a floor
that dies after about `½ log₂ β` of them (`one_twist`, `slip_every`, `thin_floors`); open is a floor that lasts for of
the size `β` doublings. For any current and coupling, what one step removes is at least the square of the turned
current still seen, over `6β` (`drop_ge_square`, Bogoliubov's inequality conditional on what is seen), and at one link
that gives `m²/(18 + 6/β)`, at least `1/73` from `β = 256` (`linkDrop_ge_sq`, `linkDrop_uniform`); at larger spacings
a move of many links needs the colour frames of its sites to agree, which in a gauge field they do not.

Along one line they agree exactly: a column of `n` links turned in one colour costs `4n + 2` plaquettes, not `6n`, and
its drop is at least `m²n²/((4n + 2)(2n + 1 + 1/β))`, rising toward `m²/8` (`col_cost`, `columnDrop_ge`), and since
links that share no plaquette add their drops exactly, every second link counts and the column's floor grows without
bound, `⌈n/2⌉ m²/(18 + 6/β)` (`drops_add`, `columnDrop_grows`); in a sheet or a cube the frames disagree by the flux
around loops (`many_links`, `quad_form`), so the obstruction to a drop at every scale is the field strength itself,
small at weak coupling (`mean_sharp`; the value, about `1.6/β` per plane, is computed). The mass gap is not proved.

## The SU(3) torus is an Eisenstein series at a point with complex multiplication

The area transform of SU(3) Yang–Mills on a torus is the Eisenstein series at `ρ = e^{iπ/3}` less its edge,
`(2π√3)^s/3 · E*(ρ, s) − Γ(s) 3^s ζ(2s)` (`su3Torus_eq_eisStar`), and every zero of `E*(ρ, ·)` other than `0` and `1`
is on the line `Re s = ½` (`eisStar_rho_zero_re`). The corner `j = 0` of the cosmological billiard is supersingular at
a prime `ℓ ≥ 5` exactly when `ℓ` is inert in `ℚ(ζ₃)`, the field of that torus (`flux_supersingular_iff_inertiaDegIn`).

## The rapidity of the step is the lattice spacing

At the coupling matched to Hecke degree `q` the fundamental Wilson weight is the step's ratio
`2√q/(q + 1) = 1/cosh η`, `η = ½ log q`. As `q → ∞` the matched coupling tends to zero, and from some degree on it
lies where the four-dimensional gap is proved (`tendsto_couplingStar`, `matched_uniformGap`); there every face weight
of the flux sum is below the Ramanujan edge of the Hecke step (`flux_weight_matched`). As `q → 1⁺` the two-dimensional
lattice torus at the matched coupling, and the torus of the Ramanujan edge above it, converge to the continuum torus
when the number of plaquettes times `η²/6` tends to the area, so one plaquette has area `η²/6` (`hecke_edge_squeeze`,
`tendsto_edge_torus_hecke`), and the rate of the edge weight is the Casimir, `(1 − H_k(η))/η² → k(k + 2)/6`
(`tendsto_one_sub_heckeEdge`). The continuum is the limit of zero rapidity. In four dimensions the gap is proved at
the couplings matched to all large primes, and is open at the small primes and in that limit.

## What comes home turned has a mass

A field that returns after `L` steps turned by an isometry `R` has `Σ ‖RX − X‖² ≤ L² Σ ‖X(n + 1) − X(n)‖²`
(`turned_poincare`). For a pair `AB = −BA` in SU(2), a vortex, this removes the zero mode, light included
(`vortex_floor_all`, `twisted_box_gap`). For Frobenius: with period `log p` and turn `χ(p)⁻¹` a wave fits exactly when
the Euler factor `1 − χ(p)p^{iω}` vanishes, and the characters with no mass at `p` are as many as the primes over `p`
in the cyclotomic field; for a quadratic character a split prime is massless and an inert prime has the vortex's value
(`fits_iff_euler_pole`, `massless_characters_eq_primes`, `quadratic_mass`).

## The gap as an index that changes only at a resonance

Along a path of symmetric operators with no kernel the number of negative squares is constant, so a step that starts
with rank one and never has a level exactly at the threshold ends with a gap (`hasNeg_iff_of_path`,
`contracts_of_path`). It is enough that a level at the threshold gains less from the coupling than the threshold does,
the place vortex stretching has in the growth of enstrophy (`not_hasNeg_of_crossing`, `gap_of_stretch_bound`). These
are finite-dimensional, and the inequality at a resonance is open for the transfer step.

## From the passage, one compression and finitely many steps at one coupling

The light layer (`Vendor/Whole/Dec29/YMLight/`, 2026-12-29) takes Alpöge and Sussman's renormalisation group and ym_gap's door as
named statements and joins them to the chain. Their cube bound along a family whose spacing follows their running puts one box of
bounded physical size on the family if their constant satisfies `K n⁴ < 1/1280`, and with the door that gives existence with a mass
gap at SU(3) (`physicalBox_of_passageAlong`, `ym_mass_gap_su3`). Their constant is extensive, at least `log 2 + 2` per coarse block,
because the last stage's fluctuation integral is bounded on both sides; keeping the vacuum part's `n⁻⁵` decay, the input becomes the
fluctuation part of `log Z` at the passage settling faster than `n⁻⁴` (`cubeDefect_le_of_split`, `ym_mass_gap_su3_of_fluctuation`).

For SU(2), from the passage coupling `P`, at most `4P + 8 log P + 118` Migdal–Kadanoff steps take any plaquette weight of curvature
`P` to the flat end, where its box defect is below `1/100` (`descentSteps_le`, `descent_flat`). From the bare coupling the count
grows like `4β` and outruns asymptotic freedom; from the passage it is fixed. The junction compares the true theory at the passage
with such a weight. It holds exactly when the free energy of the true theory over the weight is superadditive in the period
(`junction_identity`, `junction_iff`). A free energy per site cancels (`junction_of_perSite`), and a sandwich by per-site free
energies leaves the volume as slack (`slack_of_sandwich`), so pointwise bounds on the blocked density cannot give it. Wilson's own
weight at `P` has curvature `P`, and with it the junction is a compression of Wilson's theory by the passage block,
`P_β(ℓs) ≤ P_P(s) + η` (`compression_of_slack`). What is left is that compression along the family and finitely many `Purer`
comparisons at the one coupling `P`, which give the four-dimensional lattice's gap there (`uniformGap_at_passage`); together they
give a gap in physical units (`physical_gap_of_compression`). The compression is matching between scales and does not see the
group; the confinement is at one coupling. Both are open.

The steps at `P` have a window. A weight with fundamental coefficient `a` has a true box defect of about `6(2L₀)³a^{4L₀}`, from
tubes winding in time, and a Migdal–Kadanoff step sends `a` to `256a⁴`. So below `a = 1/16` the small table falls faster than the
big one, and the step fails at large boxes, with any constant (`mk_outruns_iff`, `not_purer_strong`, `not_purityStep_of_rates`, on
the leading tubes as named rates). Above the line Migdal–Kadanoff is the slower flow and the step has the right sign. Run to the
flat end, as first stated, the steps are false. Stopped at the crossover with any end box (`chain_to`, `WilsonStop`,
`physical_gap_of_stop`), what is left is `Purer` above the line and the box of one weight of influence below `1/4`; the tree has
that box below `1/14` (`defW_le_of_infl`).

The step has the form of Perelman's W. With `W = −log(1 − defB)` one step is `W(fine) = excess + W(coarse)`, the excess being the loss of free energy that is not additive in
the period (`RH.FiveProved.blockW_step`), so `Purer` holds exactly when `W` does not rise from the coarse box to the fine one, that is when the excess is not positive
(`purer_iff_mono`, `purer_iff_excess`). Where it holds at every scale for `K` steps, the fine box of side `2^K L₀` is as pure as the coarse one after them (`defB_chain_le`). It
is the same question in other words: the sign of the excess is open.

Every Migdal–Kadanoff iterate of Wilson's weight keeps a positive transfer operator in every direction, so each of its boxes is a sum of powers in its period
and carries the doubling criterion (`RH.MKSpectral.box_mkIter`, `twoWay_mkIter`, `purity_cube_mkIter`): one box of the `k`-th weight with defect at most `1/80`
purifies that weight's lattice at every larger side, and at fixed spatial sides a longer period only purifies a box (`purity_mkIter_mono`). These are statements
about one weight at a time; the sign of the excess between two of them, above, is untouched.

Adding the two proved facts the no-go left out, one vacuum at each side and the electric-flux sectors of the centre, does not give `Purer` either. A family with
one vacuum phase and one flux phase, `Z = p^V + q^V`, has all of them and still breaks the inequality at every box, with the fine defect above any `d < 1/2`
(`RH.PurerInputs.known_not_enough_with_vacuum_centre`, `not_enough_up_to_half`). Inside the family the inequality holds exactly when the step raises the flux phase's
weight per coarse site at least as much as the vacuum's, `σ_c ≤ 2⁴ σ_f` with `σ = log(p/q)` (`purer_phases_iff`), and it is forced if the step loses nothing on the
vacuum (`purer_of_cold_vacuum`). What is missing is an input about how the step moves weight between the sectors. 't Hooft's duality does not supply it either (join 510, `RH.PurerDuality`). With the duality in both forms, spectral at every
slice and the tree's own 64-twist predicate `YMCentre.Twist.DualityAll` at every box, a vacuum with an octet in the eight electric flux sectors,
`p^V + 8q^V`, still breaks the inequality at every box, with the fine defect above any `d < 8/9` (`duality_eight`, `dualityAll_eightSpec`,
`known_not_enough_with_duality`, `not_enough_up_to_eight_ninths`). The witness is 't Hooft's dual pair, the confined vacuum and a Higgs octet; the octet
cancels in every twisted function, so every twisted box is pure and the duality cannot see the defect (`defZ_twisted`). Inside the family the criterion is
again `p_c q_f¹⁶ ≤ q_c p_f¹⁶` (`purer_mphases_iff`), and the duality is a real constraint: the flux phase of `phases` fails it (`not_duality_phases`).

Two of the pieces are now proved, and the third is located. SameTable's box defect is PurityStep's for every plaquette weight
(`defB_eq_defW`, the time-slicing redone for weights). With the renormalisation invariance (`defB_renorm`), the end of the descent is
proved at the tree's own entry: the gap at `P` follows from the steps alone, at most `4P + 8 log P + 36` of them, with the box
enlarged (`uniformGap_of_steps_to_entry`). Convolution squares a weight's deviation from constant, so one step sends `ε` to `2¹⁷ε⁴`
and the flow collapses doubly exponentially (`near_conv`, `near_mkIter`). Against a theory with a finite mass every long chain of
steps into the collapse is false (`eventually_not_purer_chain`, `not_wilsonDescent_of_mass`). Between the entry and the crossover
the box needs PatchGap's slab-loss forgetting in a form that does not see the volume.

That form is now proved. PatchGap's forgetting saw the volume only because it changed the whole first slice at once; one link at a
time its constant is `2c⁻²` (`slab_forget_one`). DoublingDefect's box chain needs nothing from Dobrushin but a forgetting rate
(`trace_doubling_gen`, `defB_le_of_forget`), and the slab with both ends held supplies one from the losses of its cells
(`endForget_of_endLoss`). So slab losses with `2δt + 4δs < 1` make the box pure (`eventually_defB_small_of_endLoss`), and the descent
can stop at that criterion. What is left is to compute those losses, with the last slice frozen, for the weights near the crossover.

For Wilson's SU(2) weight they are computed. PatchGap's losses, `18/100` per spatial cell and `1395/10000` per time cell, hold with
both ends held, since the proofs see only which links are free and freezing a slice only removes links from cells (`endLoss_wilson`).
So the one-box criterion holds for every `0 ≤ β ≤ 2/5` (`smallBox_two_fifths`), the range of the gap; before it stopped at `β = 1/8`.

The descent can run Wilson to Wilson instead. The TwistedTorus session's step at a falling coupling, needed only on the window from
`2/5` to the passage coupling `P`, gives a good box at `P` (`good_at_passage`), and the passage compression needs nothing more than one small
box there (`physicalBox_of_passage_box`). So below the passage the open input is the one-box criterion at a single coupling, and unlike the
Migdal–Kadanoff descent nothing fails at the strong-coupling end, which is proved.

Above the passage the compression is the same chain run upward: a chain of doublings from `P` to the bare coupling is the compression
with block `2^k` (`compression_of_chain`), and one chain from `2/5` gives the gap (`physical_gap_of_matched`). What it adds is pacing. Under
two-loop spacing, `a ∝ β^{51/121} e^{−(3π²/11)β}` for SU(2), no chain at a fixed rate up to `11 log 2/(3π²)` keeps the block bounded
(`not_matched_oneLoop`), and a faster fixed rate compares boxes shrinking in correlation lengths. The fall must run with the coupling.

**What the comparison still lacks.** Reflection positivity, the symmetry of the axes, the volume bound and the bond-moving inequality hold for Wilson's SU(2) lattice and its Migdal–Kadanoff
step at every `β` (`RH.TwoEnds.known_wilson`). They do not compare the two: a pair with all of them can have a perfectly pure coarse box and a fine box of defect `1 − 1/m`, for any `m`
(`known_not_enough`, in [ManyVacua](../../Vendor/Whole/Dec29/TwoEnds/ManyVacua.lean)). The example is `m` equal vacua. So a proof has to say why SU(2) has only one. The proved range stays `β ≤ 11/25`.

**SU(3) and SU(2) are two ends of one path.** Hold one colour of the SU(N+1) lattice with a strength `κ`. At `κ = 0` it is SU(N+1) at `β`; it moves continuously, and as `κ → ∞` it becomes SU(N) at `β N/(N+1)`,
on every finite lattice and at every `β` (`RH.ColourMorph.morph_start`, `continuous_morphZ`, `morph_end`, in [Lattice](../../Vendor/Whole/Dec29/ColourMorph/Lattice.lean)). So the proved SU(2) box carries over: SU(3)
with one colour held hard enough has a small box for `β ≤ 33/50` (`small_held`). SU(2) with one colour held has one at every `β`
(`small_held_two`), since that path ends at SU(1), which has nothing in it. With a colour held the lattice is still reflection positive
(`heldKernel_nonneg`, `box_held`), so one box is enough, and there is a true gap at every size: SU(3) with a held colour for `β ≤ 33/50` (`gap_held`), SU(2) with a held colour at every `β` (`gap_held_two`, in
[HeldGap](../../Vendor/Whole/Dec29/ColourMorph/HeldGap.lean)). Letting the colour go again is the open part, so the gaps themselves stay where they are proved without it, `9/40` for SU(3) and `11/25` for SU(2).

## The Poincaré inequality of the gauge group, and the gap for SU(3) and SU(N) at strong coupling beyond the tree's range

Shen, Zhu and Zhu prove for SU(N) lattice Yang–Mills a Poincaré and a log-Sobolev inequality with constants independent of the volume, and
exponential decay of correlations, whenever the Ricci curvature of the group beats the Hessian of the action: `β < N²/48` in the tree's
normalisation (Comm. Math. Phys. 400 (2023), Assumption 1.1, Corollaries 4.4 and 4.11). Read on the tree's slab as the decay of the slab
correlations `chainZ t f f / λ^t` and taken as a named statement (`RH.FiveProved.ShenZhuZhu`), it gives the volume-uniform gap of SU(3) for
`β < 3/16` and of SU(N) for `β < N²/48` (`gap_su3_of_szz`, `gap_sun_of_szz`, through `uniformGap_of_slab`), past the tree's `3/20` and `1/6`
(`szz_beyond`); for SU(2) its `1/12` is below `11/25` (`gap_ranges_with_szz`). Two steps beyond their paper are part of the named statement:
the anisotropic torus, and the limit to the transfer operator's vacuum. On the group alone the Ricci flow is a homothety: from `β` it reaches
the proved gap in the last `11/100` of its flow time before extinction at `β/4` (`ricci_flow_reaches_gap`), and carries no more than the
coupling. Open: weak coupling, where the Hessian wins.

With both end slices of the slab held, the same condition gives a rate at which the first slice is forgotten at the far end (`RH.FiveProved.ShenZhuZhuEnds`, a named statement:
holding links only removes terms of the Hessian). From any such rate that beats the cube of the side the one-box inequality follows, for every `N` (`smallBox_of_forget`). So
`SmallBox` holds for SU(3) below `3/16` and for SU(N), `N ≥ 4`, below `N²/48` (`smallBox_ranges_with_szzEnds`), and the gap on the same ranges by a second route.

**Overtaken on 2026-12-31**: the forgetting `ShenZhuZhuEnds` is a theorem here (`RH.CurvatureGap.shenZhuZhuEnds`), and the gap holds with no named statement to `N²/40`; the next section.

## Curvature against the pull of the action: the gap, the strip, the area law and Poincaré's inequality for every SU(N)

2026-12-31, joins §619; `RH.CurvatureGap` (`Vendor/Whole/Dec31/CurvatureGap/`), standard axioms, no hypothesis; the proof on paper is [CURVATURE_GAP.md](../../Vendor/Whole/Dec31/CurvatureGap/CURVATURE_GAP.md).

A link is a point of a curved space, and curvature makes two walks that start apart come together. The Ricci curvature of SU(N) is `N/2`: the turns that do not commute with a given turn `X` add up to `∑‖[X, ξ_a]‖² = 2N‖X‖²` (`curvature_sum`). Let one link walk in
the field of its neighbours, proposing small turns and taking each with the probability that keeps its law, and carry the steps of one walk to the other by parallel transport. The curvature shortens the distance, the pull of the neighbours stretches it by at most `k`, and what is left is
`N/2 − k` (`walk_slope`). So the mean of a link moves by at most `a‖A − B‖/(N/2 − k)` when its neighbours do (`mean_sub_le`). For light, whose turns commute, the sum is zero and the argument gives nothing.

Write `κ = β/N`. A link lies on six plaquettes, so `k = 6κ`, and one plaquette has influence `κ/(N/2 − 6κ)`. Then it is a matter of counting neighbours:

| what is held | neighbours of a link | condition | what follows |
|---|---|---|---|
| nothing; the time links rotated away | 14 | `20κ < N/2`, `β < N²/40` | the one-box inequality and the gap (`smallBox_curvature`, `uniformGap_curvature`), Poincaré's inequality with the share `(N/2 − 20κ)/(N/2 − 6κ)` for every slab (`poincare_every_box`) |
| the links outside any region | 14 | the same | far links nearly independent in every region with every boundary (`mix_curvature`), so no zeros near the real couplings (`noZeros_curvature`) |
| the space links | 6 | `12κ < N/2`, `β < N²/24` | the area law (`wilson_loop_area`): each layer of time links forgets across the loop, and the centre makes what is left small |

The condition is Shen, Zhu and Zhu's (arXiv:2204.12737), who have the gap, Poincaré's and the logarithmic Sobolev inequality and the infinite volume below `N²/48`; the `40` comes from the rotated time links, and their criterion gives the same there. The area law with its range is the theorem of
Cao, Nissim and Sheffield (arXiv:2509.04688), after Durhuus and Fröhlich. Here the proof is a walk in discrete steps, checked by Lean, with explicit constants: the string tension is at least `log(N²/(4β) − 5)` for wide loops; at width `R` the bound is lower by `(3/2) log N / R`.

**Where it ends.** The curvature `N/2` does not grow with `β` and the pull does. `40β < N²` is `g²N > 80`: strong coupling. At a fixed `N` and weak coupling this argument says nothing, and the one-box inequality is open.

## The one statement holds at each volume at every coupling (1 January, join 871)

For every `SU(N)`, every side `L` and every `β ≥ 0` there is a `q > 1` at which the transfer operator of the four-dimensional lattice has every state above its vacuum strictly in the band (`RH.VolumeRoot.volume_root`, no hypothesis). The mass gap is one `q` for all large `L`, and that does not follow from a
`q` for each: there are operators with the first and not the second (`exchange_fails`). Lean: [VolumeRoot](../../Vendor/Whole/Jan01/VolumeRoot/).

## The smallest `SU(3)` crystal with flux (1 January, join 864)

Time runs along `(1, 1, 1, 1)` and each layer has one site. For every `θ > (2 − √3)²` there is a `b₀` such that at every `b ≥ b₀` one step forward and one back has, in each phase of the centre, one level on top and every other at most `θ` times it (`RH.CrystalStep.phase_gap`). The top levels of the phases
meet as the coupling goes to zero (`levels_meet`), so there is no such gap on all states at once. One point in each layer: it says nothing about a large volume. Lean: [CrystalStep](../../Vendor/Whole/Jan01/CrystalStep/).

## Gluons with flux are folded light (1 January, join 892)

An `SU(3)` field with one unit of flux through the plane of two steps `u`, `v` is one field of light on the box three times as wide in both. The two have the same levels; the field has no trace exactly when the light adds to nothing over the nine places that fold on one (`RH.FoldedLight.folded_light`,
`colourless_iff`). Wilson's action at `β` is the action of that light at `β/9`, with a product of numbers that carries a third of a turn (`wilson_folded`), and a field of gluons is the sum of four lights, one on each line (`four_lights`). Lean: [FoldedLight](../../Vendor/Whole/Jan01/FoldedLight/).

## Time reflection and `θ` (1 January, join 894)

Time reflection keeps Wilson's law and reverses every charge that is odd under it. So such a charge has mean zero at every coupling, the partition function with `e^{iθQ}` is real and even in `θ`, and reflection carries the law at `θ` to the law at `−θ` (`RH.StrongCP.wilson_odd_zero`,
`wilson_partition_real`, `wilson_theta_reflects`). Where the charge 1 occurs the angles it keeps are `0` and `π` (`theta_cp_points`); which of the two is not decided by it. Lean: [StrongCP](../../Vendor/Whole/Jan01/StrongCP/).

## Classical theorems first proved in Lean here

Mathlib at the version used here had none of these.

- The Tomboulis–Yaffe inequality for every gauge group with a scalar centre element (`tomboulis_yaffe` in
  [KanazawaEndgame](../../Vendor/Whole/Nov17/YmGapNewer/KanazawaEndgame.lean)); the published closing step fails for the
  quaternion group, and the proof here stops one doubling earlier.

## Where the Deligne gap of thesis chapter 9 can reach the lattice, and where it cannot

2026-12-30, joins 474 and 483; `RH.ThesisCh9` (`Vendor/Whole/Dec30/ThesisCh9/`), 37 theorems, standard axioms.

Thesis chapter 9 takes the Yang–Mills gap to be Deligne's floor `(√q − 1)²` on the supersingular Hecke graph. The tree reads the lattice gap as a strict root (`RH.PastExtremal.uniformGap_iff_root`): one `q > 1` at which every excited state of the transfer operator is strictly inside the band, which is to say its ratio to the vacuum is below `netRatio q = 2√q/(q + 1)`, the ratio of the two black-hole temperatures `T_min/T_HP` (`strictRoot_iff_ratio`).

- The floor is exact over the supersingular tower at every prime (`tower_gap`, `gap_floor_isGLB`): its uniform ratio is `netRatio q` and nothing smaller (`tower_ratio_isLUB`). Normalised, the floor is the black-hole window `1 − T_min/T_HP` (`floor_is_window`). The chapter's scanned minima were the first terms of these limits.
- A prime therefore certifies at most a lattice mass `log cosh η_q` per spacing: at `q = 2` about `0.059` (`prime_root_mass`). A continuum limit needs the mass in lattice units to go to zero, so its roots must sit at `q → 1`, and the AdS dimension of the horizon with that Hecke degree goes to infinity (`root_q_tendsto_one`, `adsDim_tendsto`). No supersingular network has degree between 1 and 2.
- On the critical surface of several primes the gap is one operator bound at every level (`surface_gap_every_level`), the primes decouple (`pair_decouple`), and the joint floor is reached along the tower (`joint_floor_sharp`).

What it means for the proof: one Hecke step per lattice step reaches only a gap of `log(3/(2√2))` per spacing. One Hecke step need not be one lattice step: a block of `b` time steps with `b δ > log(3/(2√2))` is a strict root at `q = 2`, the AdS₅ degree, boundary dimension `4`, in every large volume (`blocked_root_two`). So the physical dimension and the prime agree, and the continuum asks for that block, about `0.059` correlation lengths long, to be a root in every volume: the growing box of the open link. The reading of weak coupling as the black hole at large dimension was tested against the running and fails (LIVE_PROOF §5, 2026-12-30).

Tested the same day against large-`N` lattice thermodynamics (numbers, LIVE_PROOF §5, 2026-12-30): the AdS₅ hole at `d = 4` has the structure of deconfinement (first order, zero pressure at `T_c`, negative pressure when supercooled, a trace anomaly falling as `(T_c/T)²`, conformality approached at the lattice's rate above `2T_c`), and misses near `T_c`: its `T²` term is twice the lattice's in units of the latent heat, and its trace anomaly peaks at `1.089 T_c` where the lattice's sits at `1.01 T_c`. It takes the scale as input, so it does not bear on the zero-temperature gap. The AdS numbers are theorems on the tree's closed forms (`RH.ThesisCh9.ads5_thermal`): the trace anomaly `2(d − 1)ρ^{d−2}`, the tail's `9/4`, the peak at `8/(3√6) T_c` with height `2187/2048` of the latent heat.

The same day, the horizon with a running coupling (numbers, LIVE_PROOF §5): the Einstein–dilaton black holes of improved holographic Yang–Mills, with the β-function fixing the dilaton potential in the UV and confinement fixing it in the IR, on a flat boundary so that the scale comes from the running. In units of its latent heat the `T²` tail is `1.21` against the lattice's `1.13 [0.92, 1.40]`, the trace anomaly peaks at `1.03 T_c` against `1.01`, and the sound speed follows the lattice from `1.1 T_c` up. Across a scan of its two infrared parameters the tail stays in `[1.00, 1.38]`. Corrected the same day: this coupling does not run like Yang–Mills. In the potential the term `V₁√V₃ λ^{7/3}` outgrows the one-loop term from `λ ≈ 2·10⁻³` up, the two-loop coefficient is reproduced only below `λ ≈ 10⁻¹⁶`, and the model's β-function is `11` to `249` times the two-loop one over `0.01 ≤ λ ≤ 3`. What halves the fixed-dimension hole's `9/4` is a confining dilaton potential whose two parameters were fitted to lattice data, so the match tests no statement of ours. The tree's running is `YangMills.RicciFlow.hatBeta_coarse` and `RH.YmChainJoins.blocked_length_unbounded`, and there it is the gap's open input: the block that `RH.ThesisCh9.blocked_root_two` asks, `b > log(3/(2√2))/δ`, is a bounded physical time only if `δ/a` stays positive, which is link 5.

Joined in Lean the same day (`ThesisCh9/BlockedRunning.lean`, join 507): in physical time the root at `q = 2` sits at `log cosh(½ log 2) ≈ 0.0589` correlation lengths, so a bounded root time is the continuum gap (`rootTime_bounded_iff`). Under the exact running, the Ricci flow of `S³`, the block from any coupling to the edge `11/25` of the proved gap has one physical size and lands on the root there (`running_block_fixed`, `ricci_root_two`); the Migdal–Kadanoff block takes 3% more doublings and outgrows every physical length (`mk_block_unbounded`). The open input is the way back from `11/25` at the running's rate (`RH.WeakCoupling.OneStepAbove`).

## Thesis chapter 8: the gauge group on the tree's `E8` roots and octonions (joins 520–523, 2026-12-30)

`Vendor/Whole/Dec30/ThesisCh8` (`RH.ThesisCh8`, 33 theorems, standard axioms). Every `E8` root has the same inner-product profile, so §8.3.5's "every row sums to 144" is the root system, not a coupling; the colour-neutral 72 is the centraliser of the colour `A₂`. The integral octonions carry a whole Hurwitz group on exactly the three Fano lines through `e₇`, which picks out the axis the chapter calls time (speculative identification). With `SU(2)_L` on the root `e₃ + e₄`, colour on coordinates 5–7 and `Y = T₃R + (B − L)/2`, the roots of one weight of the outside `SU(3)` are one Standard Model generation with a right-handed neutrino, and the outside `SU(3)` carries it to three: that `SU(3)` counts generations, and the `[111]` projection is the `U(1)` of `E₆ ⊃ SO(10) × U(1)`, not hypercharge. The Hurwitz units and `(1 + i)` times them are the `F₄` roots, and `ω = (1 + i + j + k)/2` realises the triality of `so(8)` as `2T/Q₈`.

## The centre's heat inequality on the tree's `ℤ/2` fabric (joins 554, 555, 562, 563, 2026-12-30)

Ginibre's inequality holds for the `ℤ/2` gauge theory at every coupling (`RH.CentreHeat.ginibre`). The twist's free energy on a fixed box is at most
logarithmic in `β` for SU(2) and grows like `2β` times the transverse area for the centre (`RH.TwistCost.twist_cost_su2`, `twist_cost_centre`). Written in
the tree's own gauge theory, CentreHeat's box on the cube is the fabric's `gaugeSum` (`RH.CentreFabric.zb_eq_gaugeSumTw`), the twisted flux costs its
area (`twisted_flux_area`), and the heat inequality fails at weak coupling on every cube of side `L ≥ 2` (`heat_fails_fabric`). Stitched to ym_gap's `ℤ/2`
chain, the second distance in all six twist classes comes from its Peierls bound (`RH.CentreStitch.twisted_flux_area_of_peierls`, `gaugeSum_eq_cubeSum`).

## The twisted box at one loop: an exact purity, one transfer matrix, and a tunnelling (2026-12-31)

Lean: `Vendor/Whole/Dec31/OneLoop/` (`RH.OneLoop`), joins 712, 716, 726. Link 5 did not move; this is what the determinant sees and what it cannot.

- **The purity exactly.** `lap_purity_exact`, `det_purity_exact`: `(det lap t A)²/det lap (2t) A = ∏ᵢ ((yᵢᵗ − 1)/(yᵢᵗ + 1))² = ∏ᵢ tanh²(tθᵢ/2)`, with
  `yᵢ + 1/yᵢ = 2 + αᵢ` over the eigenvalues of the twisted slice Laplacian. The volume term `t Σ log yᵢ` of `log det` cancels exactly (it sharpens
  `RH.TwistedTorus.lap_purity`).
- **One transfer matrix.** `T a = [[a, −1], [1, 0]]` is a rotation for `|a| < 2`, the edge at `a = 2`, a boost for `a > 2` (`trace_rotation`, `edge`,
  `trace_boost`). Each mode of the twisted box is a boost, `det circ = tr T(2 + α)ᵗ − 2` (`circ_det_trace`); the racket's handle is a boost at the prime's
  scale and a Ramanujan body a rotation (`handle_boost`); the amplituhedron's lens row is a chain of `T`'s (`lens_chain`).
- **The one-loop mass.** `one_loop_mass`: every mode of the twisted torus of side `l` has rapidity at least `log(1 + 2/l)`, and the half-turn wave at most
  `π/l`. The one-loop mass closes like `1/l`: a large box sits near the edge `a = 2`, where the Gaussian fails.
- **The flux splitting is a tunnelling, and it is the swap count.** `sectors_one_loop`: the two electric flux sectors have one one-loop limit; the
  determinant does not see the flux. `tunnelling`, `splitting_is_swaps`: their splitting is `Z1 ≤ e^{−βδ}`, and the number of swaps is `artanh(Z1/Z0)`
  (`RH.SwapGrowth.swaps_eq_artanh`). `swaps_two_sided`: at least `½ t e^{−2βl²}` swaps.

**What it teaches.** The twisted box has two scales: a one-loop mass of order `1/l` that closes as the box grows, and a tunnelling exponentially small in
`β`. A gap on `ℝ⁴` has to come from the second. The open step is the tree's growth inequality for the swaps, `κ(2l) > κ(l)/4`
(`RH.SwapGrowth.thickness_decides`), where light sits exactly on the line `κ(2l) = κ(l)/4`.

**The crystal along the colour morph** (`Vendor/Whole/Jan01/CrystalMorph`, 2027-01-01, join 932). `RH.CrystalStep`'s smallest
`SU(3)` crystal with flux, with one colour held as `RH.ColourMorph` holds it. Its steps are half-turns of the Wick ladder: a mode of
strength `s` moves by `tan` of half the turn of the rung `q = (4 + s)/(4 − s)`, whose sine is `s/4` (`RH.CrystalMorph.stepOf_eq_tan`,
`rr_wick`); the slow colours of `SU(3)` are the rung `q = 3`, `tan² 15°` (`slow_is_strong_rung`). The held colour lifts the centre at
first order: on the flux its overlap reaches `1 + √3`, on the vacua of the other two phases at most `√5`, since
`|φ†Cφ|² + |φ†Sφ|² ≤ |φ|⁴` (`centre_lift`); it has its own mode, exactly `4 − (1 + √3) cos a cos b + 2 sin a sin b`, whose step has
`f + 1/f = 1 + √3` (`held_pair`, `held_step`). At the end of the morph the `ℤ₃` flux is `SU(2)`'s flux `−1` at half the coupling
(`end_face_flux`, `end_face_plain`), and the Hessian of that `SU(2)` crystal (`face_hessian`, `end_hessian`) splits into three colours
(`su2_colours`): `σ_x` and `σ_z` are `GaussChain`'s chain at strength `4/3`, the rung `q = 2`, step `3 − 2√2` (`modes_x`, `modes_z`,
`su2_step_rung`), and `σ_y` is flat (`flat_y`), because the flux on the four clock–shift faces has Pfaffian `0` mod 2. The path between
the two ends is numerics (`dag/plans/2027-01-01_crystal_colour_morph.md`): it crosses the Weinberg angle without singling it out.

**The colour morph on the shtuka** (`Vendor/Whole/Jan01/CrystalMorph/Shtuka.lean`, 2027-01-01, join 970). The crystal's
transfer equation `f + 1/f = 8/s` is, through the Cayley map `c(x) = (1 − x)/(1 + x)`, the Ihara circle `c(f)² = 1/q` of the Brandt
step `T_q` at the rung `q = (4 + s)/(4 − s)` (`RH.CrystalMorph.recursion_iff_circle`, `step_eq_cayley`), and as a boost it is
Einstein's addition of two half-steps: `s/4 = spd q`, the step is `spd √q` (`step_is_speed`, `step_is_half_rapidity`). The step times
`q − 1` is the Ramanujan floor `(√q − 1)²` (`step_floor`), so at every prime the greatest lower bound of the gaps of the supersingular
tower is a crystal step (`tower_floor_is_step`): twice the slow step of the `SU(3)` crystal at `ℓ = 3`, the step of the `SU(2)` end at
`ℓ = 2` (`slow_links_are_T3_floor`, `su2_end_is_T2_floor`). At 167 every cusp eigenvalue of `B₂(167)`, the network α is read from,
lies at least the `SU(2)` end's step below the photon, and the zeros of its Ihara factor are the Cayley preimage of that step
(`alpha_network_crystal`, `alpha_spectrum_crystal`); on `B₃(167)` the same with the slow step (`colour_network_crystal`). So the colour
morph runs from the Ihara circle of `T₃` to that of `T₂` (`morph_ends_on_shtuka`). It is one function of the rung on both sides, the
Wick ladder read as a translation: it does not make the Wilson step a Brandt step (`RH.FixedNetwork.no_fixed_network_su3`), and it
meets α's network only at the edge of its band, far from where α's value is read.

**Along the compression from rank 32 down to `E₈`** (`Vendor/Whole/Jan01/CrystalMorph/Compression.lean`, 2027-01-01, join 977).
Going up eight ranks of `RH.ShtukaFamily` boosts the photon by `ε⁴` and multiplies the theta series by `Θ_E₈ = E₄`; from 24 to 32
the extremal series is `Θ_E₈ Θ_Λ` less the 240 roots (`RH.Rank24Ladder.thetaBW_eq`). At the rung `q = p^{8k−2}` of the photon's outer
pair the crystal's step is `spd(p^{4k−1})`, the speed of the centre mode (`RH.CrystalMorph.photon_step`), and each step of compression
adds `spd(p⁴)` to it by Einstein's rule (`step_compress`). The compression factor's first coefficient is `E₈`'s 240 roots, the root set
of α's derivation and the base `6σ₂ − 4H` of its digits read from `B₂(167)` (`alpha_base_is_compression_roots`). Ramanujan's band
`|λ| ≤ 2√q` is `(q − 1) f ≤ q + 1 − λ ≤ (q − 1)/f` with `f` the crystal's step (`band_is_crystal_roots`; at 167,
`alpha_network_band`). At rank 8 only the photon is left (`compression_to_e8`), so `E₈` has no gap floor for a crystal step to meet;
what it passes to α is its 240 roots. No link of the crystal sits at the ladder's rungs.

## The gap is that the vacuum has no bottleneck (1 January, join 987)

For `β ≥ 0` the lattice gap `UniformGap N β` holds exactly when there is one `h > 0` such that, on every large side, a set of slices to which
the vacuum gives at most half its weight sends out at least `h` times its weight in one step of time
(`RH.Bottleneck.uniformGap_iff_noBottleneck`, no hypothesis), by Cheeger's inequality on any measurable space (`cheeger`) and its converse.
So it is at the couplings where the gap is proved (`noBottleneck_ranges`). It is an equivalence: at weak coupling it is open as before.

## Log-Sobolev for one link, in every volume (2 January, join 1021)

For Haar measure on `SU(N)` the entropy of a positive polynomial `p` of the matrix entries is at most `(1/N) ∫ Γ(p, p)/p` (DeepMind's Lean, ported; the constant is the curvature's:
`Γ₂ ≥ (N/2) Γ`). Haar measure is the law of a link at `β = 0`. With the others held, a link of the lattice feels at most six plaquettes, so its weight varies by a factor at most
`e^(12β)`, and its law satisfies the same inequality with constant `e^(12β)/N`, for every `β ≥ 0`, every configuration of the others and every volume (`RH.LogSobolev.logSobolev_link`).
Poincaré's inequality follows, with `2e^(12β)/N` (`poincare_link`); at `β = 0` it is the gap `N/2` of the Laplacian (`poincare_haar`). This is one link and not the slab, where the tree has
Poincaré's inequality at `β < N²/40`; the constant grows with `β`, and no range is widened.
