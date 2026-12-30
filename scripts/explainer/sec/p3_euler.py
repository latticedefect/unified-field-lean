"""How the primes combine. Every dial before this section belongs to one prime; here they are put together, by sorting the grids in a grid.

The idea: a grid six times as sparse is the overlap of one grid twice as sparse and one three times as sparse, in exactly one way. A walk along a
line that is in neither meets every mix of "every second" and "every third" once; and the overlap remembers its pair, since the one grid is the
points whose triple lies in it and the other the points whose double does. So a count of all the grids, the sparse ones weighing less, is an area,
a box, a product with one side for each prime. Along one side the prime does get in its own way: roads meet, and taking back what is counted too
often is the last term of the quadratic of p3_quadratic. So a side blows up at the first of that quadratic's roots, and its formula at both, the
horizons: one spinning hole for each prime. The product then stops for one reason only, that there are infinitely many primes, and it stops in
layers: every prime once gives out at one; every prime twice is the same sum with the exponent doubled, so it gives out at one half. The viewer
should leave knowing why primes multiply, where the prime at the end of the quadratic comes from, and why one half is where the second layer ends.

Claims:
- three grids twice as sparse, four three times, twelve six times, in the square grid -> listed by the code from their normal forms (a, 0), (b,
  d), a d = n, 0 <= b < d; Vendor/Whole/Dec24/GravityLaw/CoverL.lean:178 cover_count_all (sigma(n) of index n)
- each of the twelve is the overlap of one pair, once -> checked in `prepare` on the grids drawn; in the tree as a sum over covers of covers, each
  once, for coprime degrees: Dec24/GravityLaw/CoverAll.lean:341 coverAll_coprime
- a walk of six steps along a line that is in neither meets every mix of two and three once, so the overlap is six times as sparse -> the residues
  modulo six; the same step in the tree's proof: CoverAll.lean:68 sum_residues (under coverAll_coprime, through :105 blk_div_coprime)
- the pair is the only one: blue is exactly the points whose triple is gold, pink exactly those whose double is -> elementary (two and three are
  coprime); checked in `prepare` for all twelve pairs. The hops drawn are on the pair's own grid
- a sum over all the grids is the product over the primes of the sums over their towers -> CoverL.lean:164 cover_product, :125 wave_cover_sum;
  plain counting: :188 vacuum_cover_sum. The sparse grids must count for less: unweighted the sum is infinite, and not every function will do,
  only one that a step multiplies. Drawn: plain counting; the bars first count every
  grid once (sigma(n), the tallest always at one height), then a grid of index n weighs n^(-2.2) (the sum needs an exponent above 2); every area and
  the box are to that scale. For zeta itself: classical (Euler, 1737)
- down by two, twice: nine roads, seven grids, the doubled grid reached three times -> counted in `prepare`; CoverSum.lean:166 coverOp_coverSum
  (each grid two floors up comes back p more times: two extra on the second floor, six on the next; the lights run down the roads that count); the counts 1, 3, 7, 15: :57 cover_count
- the tower adds up to 1 / (1 - l x + p x^2) -> CoverEuler.lean:73 cover_euler, :142 cover_count_hasSum (counting: l = p + 1)
- the tower blows up at the first root it meets, the larger, and its formula at both; they are the horizons r = 1/(2x) of the hole of mass l/4 and
  spin root p / 2 -> CoverEuler.lean:158 euler_denominator_horizon, :165 euler_pole_iff_horizon. This is an identity for the denominator of one
  factor. For plain counting at five the quadratic is x^2 - 6x + 5, the very hole of p3_kerr (six grids five times as sparse). The sum itself runs
  only as far in as the outer horizon; from there on the drawn curve is the formula (dashed)
- plain counting has roots p and 1 at every prime -> CoverEuler.lean:178 vacuum_poles; the shells of E8, 240 sigma_3(n) vectors, have p^3 and 1,
  the far end when lengths are measured in powers of p^3 ("each on its own scale"; the scale is on screen) -> Theorems/Thm_RH_DLadder_rE8_eq.lean:33 rE8_eq. The figure is E8's 240
  shortest vectors in its Coxeter plane
- a curve's function is the product of its local factors, its dials inside the edge at every good prime ->
  Dec24/DensityFunctional/EulerLSeries.lean:80 hasProd_localFactor_lSeries; Dec14/FreyStitch/SpinCircle.lean hasse_bound; drawn: y^2 + y = x^3 -
  x, counted by the code, in the opening too. At 37, its one bad prime, there is no pair of roots and the dial is left empty and grey
- the note of the billiard: CoverL.lean:125 wave_cover_sum; its dials are Hejhal's numbers from p3_billiard, inside the edge at every prime up to
  97; for every note and prime: open, Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson. Never at the far end, where the number is p + 1: proved, for
  every odd note and every prime -> Dec25/ColeyProblems/RamanujanBianchi.lean:321 lam_lt
- the grids inside a row of points are one for each whole number, and their weighted sum is zeta, with one root for each prime -> classical
- layer k of the primes, the sum of p^(-k s), converges exactly for k s > 1; the first gives out at one, the second at one half, where it is the
  first layer's sum at one -> Dec24/PrimeLayer/DeepLayers.lean:53 layer_summable_iff, :65 critical_line_is_second_layer
- at one, twice the digits adds almost the same step again: the steps tend to log 2 (0.627, 0.680, 0.692, 0.693) -> classical (Mertens). Drawn:
  the primes with 1, 2, 3-4, 5-8 and 9-16 digits, from exact counts of primes (`prepare`); the steps past sixteen digits are log 2
- seen from the other side the second layer gives out at one half too, and that is the one point where neither holds ->
  Dec24/PrimeLayer/LayerLadder.lean:407 seam (for the layers from the second on)
- right of one half a zero of zeta is a zero of the first layer alone, continued -> DeepLayers.lean:249 firstZeta_zero_iff, :151
  deepSum_differentiable; there is none -> :253 firstZeta_ne_zero (from the Riemann hypothesis, proved)
- the product says nothing about zeros: it holds only right of one -> DeepLayers.lean:224 zeta_layers, :58 first_layer_iff
- the flip carries zeta across the strip, and says of a zero only that its mirror image is one too -> classical (Riemann, 1859);
  LayerLadder.lean:384 zeta_mirror
- a zero off the line would tip the balance: again and again it brings a surplus of primes into a stretch, which the size at infinity would have
  to pay for, and it cannot -> `PrimeTarget`, `seed_surplus`, `arithmeticBound`, `critical_line_of_comparison` (files in p2_price's docstring);
  dag/plans/2026-12-25_big_picture.md 3.3. The last picture is a schematic drawing (said on screen): all the primes on one arm and the ordinary
  size on the other, as in p2_balance; the dots on the line are the first eleven zeros (mpmath); two neighbours meet and leave the line as a pair,
  as in p1_riemann; the tilt and the red beads are drawn, not computed
- every number system has a line like that, and so does every way of sorting by remainder, and every curve: zeta's own line gives none of these bounds. The lines used: Dedekind's zeta
  function of the field (extended hypothesis, `RH.AlpogePortErh.erh`), the functions of the remainder's characters (`RH.AlpogePortTargets.dirichletCriticalLine`), the function of the curve
  (Dec26/CurveExplicit/CurvePrimeSum.lean:48 explicitInput_curve, `curveF_zero_re`) -> proved, all three. Drawn: the zeros up to 55 for the square grid's numbers and for
  sorting by four, which are the same two functions, zeta and one character's; up to 31 for y^2 + y = x^3 - x, whose lowest one stands at the foot: its rank is one (PARI, `prepare`)
- with the lines settled, square-root error for the primes (up to log squared) -> in every number field, Galois or not: Dec26/NFExplicit/RieszVonKoch.lean:931
  psiBoundK_all; in every remainder class prime to the modulus (the others hold one prime at most: "that has room for them"), one constant for all moduli:
  Dec26/PrimesInAP/PrimesInAP.lean:462 psiAP_bound_uniform. "As even as they can be", as in p1_riemann: that the error does reach the size of the
  square root again and again -> classical
- the misses on every elliptic curve over the rationals cancel as well: the sum of a_p log p up to x is at most C x log^2 x, where Hasse's bound alone allows x^(3/2)
  -> Dec26/CurveExplicit/CurvePrimeSum.lean:240 curve_trace_sum_bound. A curve's miss is p3_quadratic's
- drawn (`even_sums`, computed): (psi_K(x) - x)/sqrt x for the square grid's numbers and (psi(x; 4, a) - x/2)/sqrt x for a = 1, 3, x from 20 to a million on a log
  scale, walls at two square roots and at one; for y^2 + y = x^3 - x the sum over p up to 60000 over x, walls at 3, and the same sum with |a_p| (138 at the end). That
  they stay between those walls forever is not claimed; the theorems have log squared more. The curve's sum is drawn with the sign of p1_bsd: up is over, more points than one an hour
Changed from the last cut: (27 December) a breath after beats 2, 3 and 8. (26 December) the never-at-the-far-end clause of beat 6 and beat 10 are new; the beam leaves at the end and the line of zeros stays for p3_one.
"""
import itertools
from kit import *
from engine import cue as word_at

TITLE = 'How the primes fit together'
BEATS = [
    ("Every dial so far belonged to one prime. But the primes never end. So how do they fit together?", 0.1),
    ("Look for grids inside a grid. Three are twice as sparse, four are three times as sparse. Lay one of each together, and the points they "
     "share make a grid again, six times as sparse.", 0.1),
    ("Every pair gives another, all twelve there are, once each. Walk along a line that's in neither, and each mix turns up once before they "
     "meet. And gold remembers its pair: three blue steps, or two pink, always land on gold. Different primes are strangers.", 0.7),
    ("So count every grid, the sparse ones for less. Put the twos along one edge and the threes along another, and the sum is an "
     "area. Bring in the fives, and it's a box: one side for each prime, multiplied. That's Euler's product.", 0.8),
    ("What's one side made of? One prime, again and again, and there the roads do meet: go down by two, twice, and three of the nine end on "
     "the same grid. Take back the extra ones, and the tower adds up to one over our quadratic.", 0.1),
    ("So a side blows up at the first of the two roots, and its formula at both. For the prime five, they're the horizons of the very hole we "
     "met. Each prime brings one spinning hole, and their towers multiply to the whole.", 0.1),
    ("Add up anything that a step only multiplies, and the dials move. Plain counting, or the shells of E eight, each on its own "
     "scale: every dial at the far end. A curve: all inside the edge. A note of the billiard: never at the far end, and inside too, as far as we've looked.", 0.1),
    ("So where does it break? Take a single row of points, with one grid inside it for each whole number. Add them up: that's Riemann's zeta "
     "function. No one prime breaks it: there are just too many. So peel them in layers: every prime once, twice, three times.", 0.1),
    ("Now let the sparse ones count for more. At one, the first layer gives out: double the digits, and it climbs almost the same step again, "
     "forever. The second counts each prime twice, so half the exponent does the same: it gives out at exactly one half.", 0.8),
    ("From the other side, the flip shows the same, and one half is the seam. Right of it, only the first layer could hide a zero. The product "
     "can't say: it stopped at one. The flip gets across, but only to say a zero has a twin. What settles it is the balance: a zero off the "
     "line would tip it.", 0.9),
    ("Every number system has a line like that, and so does every way of sorting by remainder, and every curve. With the lines all settled, the primes are as "
     "even as they can be, in every number system, and in every remainder class that has room for them. And the misses on every curve cancel just as well.", 0.9),
]

C2, C3, C5 = BLUE, PINK, TEAL                                # the colours of the primes two, three and five in this section
W0 = 2.2                                                     # a grid of index n weighs n^(-W0) in the box
LAY = (BLUE, GOLD, TEAL)                                     # the three layers
SEVEN = (2, 3, 5, 7, 11, 13, 17)


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def lab(ax, x, y, s, a, color=WHITE, size=22, ha='center', va='center', z=9, **kw):
    if a > 0:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=z, **kw)


def flip_arrow(ax, p, q, a, rad=0.5, color=WHITE, lw=2.8, head=22, z=8):
    """The flip, everywhere in the film: one curved double arrow."""
    if a > 0:
        ax.add_patch(mp.FancyArrowPatch(p, q, arrowstyle='<|-|>', mutation_scale=head, lw=lw, color=color, alpha=min(1, a),
                                        connectionstyle=f'arc3,rad={rad}', shrinkA=6, shrinkB=6, zorder=z))


# ------------------------------------------------------------------------------------------------------ the grids in a grid

def normal_forms(n):
    """The grids of index n in the square grid: (a, b, d) for the one spanned by (a, 0) and (b, d) (x runs mod a on the row y = 0)."""
    return [(a, b, n // a) for a in range(1, n + 1) if n % a == 0 for b in range(a)]


def member(g, x, y):
    a, b, d = g
    return (y % d == 0) & ((x - (y // d) * b) % a == 0)


L2, L3 = normal_forms(2), normal_forms(3)                    # in this order: rows even; columns even; checkerboard ...
PAIR = (1, 3)                                                # the pair shown large: columns two apart, and the third slanted grid
FOUR = [(1, 0, 4), (2, 1, 2), (4, 0, 1), (2, 0, 2), (4, 2, 1), (4, 1, 1), (4, 3, 1)]          # index 4, the doubled grid in the middle


EIGHTS = [(1, 0, 8), (4, 0, 2), (2, 0, 4), (2, 1, 4), (8, 2, 1), (8, 3, 1), (8, 4, 1)]           # seven of the fifteen of index 8


def key(g, m):
    return frozenset((x, y) for x in range(m) for y in range(m) if member(g, x, y))


@lru_cache(maxsize=None)
def road_list():
    """Which grids of index 4 lie in which of index 2: nine roads."""
    return [(i, j) for i in range(3) for j in range(7) if key(FOUR[j], 4) <= key(L2[i], 4)]


def check_grids():
    six = {key(g, 6) for g in normal_forms(6)}
    got = [key(g, 6) & key(h, 6) for g in L2 for h in L3]
    assert len(L2) == 3 and len(L3) == 4 and len(six) == 12 and len(set(got)) == 12 and set(got) == six
    x, y = np.meshgrid(np.arange(12), np.arange(12))
    for g in L2:                                             # gold remembers its pair: blue is where the triple is gold, pink where the double is
        for h in L3:
            gold = lambda a, b: member(g, a, b) & member(h, a, b)
            assert (gold(3 * x, 3 * y) == member(g, x, y)).all() and (gold(2 * x, 2 * y) == member(h, x, y)).all()
    x, y = np.meshgrid(np.arange(-4, 5), np.arange(-4, 5))
    seen = {member(g, x, y).tobytes() for g in EIGHTS}
    assert all(g in normal_forms(8) for g in EIGHTS) and len(normal_forms(8)) == 15 and len(seen) == len(EIGHTS)
    assert sorted(FOUR) == sorted(normal_forms(4)) and len(road_list()) == 9
    assert [sum(j == k for _, j in road_list()) for k in range(7)] == [1, 1, 1, 3, 1, 1, 1]


@lru_cache(maxsize=None)
def box_points(nx, ny):
    x, y = np.meshgrid(np.arange(-nx, nx + 1), np.arange(-ny, ny + 1))
    return x.ravel(), y.ravel()


def patch(ax, cx, cy, w, h, s, layers, a=1.0, base=0.5, ms=None, frame=0.0, fcol=GREY, z=3):
    """A window w x h on the grid of spacing s centred at (cx, cy). layers: [(mask function, colour, size, alpha)], over the grey grid."""
    if a <= 0.004:
        return
    x, y = box_points(int(w / 2 / s + 1e-6), int(h / 2 / s + 1e-6))
    ms = ms or 11 * s ** 0.8
    if frame > 0:
        ax.add_patch(mp.FancyBboxPatch((cx - w / 2, cy - h / 2), w, h, boxstyle='round,pad=0,rounding_size=0.12', fc='#141925', ec=fcol, lw=1.6, alpha=a * frame,
                                       zorder=z - 0.5))
    if base > 0:
        ax.plot(cx + s * x, cy + s * y, 'o', ms=0.55 * ms, color=GREY, alpha=a * base, mec='none', zorder=z)
    for f, col, k, al in layers:
        if al > 0:
            m = f(x, y)
            ax.plot(cx + s * x[m], cy + s * y[m], 'o', ms=k * ms, color=col, alpha=a * min(1, al), mec='none', zorder=z + 0.2)


BIG = (9.60, 3.62, 8.4, 5.5, 0.66)                           # the large window: centre, size, spacing
HEAD2 = [(3.40, 5.42 - 1.92 * i) for i in range(3)]          # the three on the left, the four on top
HEAD3 = [(6.15 + 2.3 * j, 7.42) for j in range(4)]
TH = (1.66, 1.66, 0.25)


def between(u, p, q):
    return tuple(lerp(c, d, u) for c, d in zip(p, q))


def scene_open(fig, ax, t, B):
    """Beat 0: three dials, where the three pictures of the section before stood; then more and more of them, side by side with nothing between
    them; at the end each shrinks to a point, and the points make a grid."""
    ta = B.s(1) - 0.7
    if t > ta + 1.6:
        return
    t1 = cue(B, 0, 'But the')
    u = ease((t - t1 + 0.2) / 3.4)                           # one camera move, from the first three to all of them
    z = 3.7 * (1.02 / 3.7) ** u
    k_ = (3.7 - z) / (3.7 - 1.02)
    cx, cy = lerp(4.3, 1.37, k_), lerp(4.5, 7.15, k_)
    dot = at(t, ta, 0.6)
    X0, Y0, _, _, S_ = BIG
    for k, p in enumerate(primes_upto(400)[:70]):
        p, (row, c) = int(p), divmod(k, 14)
        x, y = cx + z * c, cy - 1.36 * z * row
        if not (-2 < x < 18 and -2 < y):
            continue
        q = at(t, -0.6 + 0.85 * k, 0.7) if k < 3 else at(t, t1 - 0.2, 0.5)
        a = q * (1 - 0.13 * row)
        if dot > 0:
            go = at(t, ta + 0.15 + 0.015 * k, 1.1)
            tx, ty = X0 + S_ * (min(c, 12) - 6), Y0 + S_ * (4 - 2 * row)
            ax.plot([lerp(x, tx, go)], [lerp(y, ty, go)], 'o', ms=lerp(9, 6, go), color=mix(YELLOW, GREY, go), alpha=a * dot * (1 - at(t, ta + 1.2, 0.4)), mec='none', zorder=4)
        if dot >= 1:
            continue
        size = lerp(15, 34, (z - 1.02) / 2.68)
        num = min(1.0, max(0.0, (size - 18) / 4)) * (1 - dot)     # a number goes when it is too small to read
        v = trace37(p) / math.sqrt(p) + (0.35 * math.sin(0.9 * t + 1.7 * k) * (1 - u) if k < 3 else 0.0)
        if p == 37:                                          # the curve's one bad prime has no pair of roots
            ax.add_patch(mp.Circle((x, y), 0.27 * z * (1 - 0.8 * dot), fill=False, ec=DIM, lw=2, alpha=0.8 * a * (1 - dot)))
            lab(ax, x, y, str(p), 0.7 * a * num, GREY, size)
            continue
        medal(ax, x, y, 0.27 * z * (1 - 0.8 * dot), max(-1.95, min(1.95, v)), a * (1 - dot), t, k, ms=lerp(7, 15, (z - 1.02) / 2.68))
        lab(ax, x, y, str(p), a * num, WHITE, size)


def scene_grids(ax, t, B):
    """Beats 1 and 2: the grids inside, the overlap, the table of twelve."""
    a = at(t, B.s(1) - 0.2, 0.8)
    tw = cue(B, 2, 'Walk along')
    away = 1 - at(t, tw - 0.55, 0.6)
    if a * away <= 0:
        return
    a *= away
    t2, t3, tl, ts = cue(B, 1, 'Three are'), cue(B, 1, 'four are'), cue(B, 1, 'Lay one'), cue(B, 1, 'the points they')
    cx, cy, w, h, s = BIG
    small = at(t, B.s(2) - 0.1, 0.9)                         # the big window goes to its place in the table
    i0, j0 = PAIR
    cell = (HEAD3[j0][0], HEAD2[i0][1]) + TH
    big = between(small, BIG, cell)
    # which grid is lit in the big window
    lit = [(t2 - 0.1 + 0.62 * i, L2[i], C2, HEAD2[i]) for i in range(3)] + [(t3 + 0.1 + 0.55 * j, L3[j], C3, HEAD3[j]) for j in range(4)]
    layers = []
    for t0, g, col, _ in lit:
        layers.append((lambda x, y, g=g: member(g, x, y), col, 1.35, at(t, t0, 0.22) * (1 - at(t, t0 + 0.42, 0.25))))
    g, k = L2[i0], L3[j0]
    b, c = at(t, tl + 0.75, 0.5), at(t, tl + 1.35, 0.5)      # both have landed
    sh = at(t, ts + 0.1, 0.8)
    both = lambda x, y: member(g, x, y) & member(k, x, y)
    layers += [(lambda x, y: member(g, x, y), C2, lerp(2.3, 1.1, sh), b * (1 - 0.70 * sh)), (lambda x, y: member(k, x, y), C3, 1.05, c * (1 - 0.62 * sh)),
               (both, GOLD, 1.6 + 0.4 * math.exp(-((t - ts - 0.7) / 0.35) ** 2), sh)]
    patch(ax, *big, layers, a=a, base=0.75, frame=small, fcol=GOLD)
    # the cell of the shared grid: six of the old points
    q = at(t, cue(B, 1, 'six times') - 0.3, 0.7) * (1 - small)
    if q > 0:
        S = big[4]
        P = np.array([(0, 0), (2, 1), (2, 4), (0, 3)]) * S + np.array([big[0], big[1]])
        ax.add_patch(mp.Polygon(P, closed=True, fc=GOLD, ec=GOLD, lw=3, alpha=0.22 * q * a, zorder=2.8))
        ax.add_patch(mp.Polygon(P, closed=True, fill=False, ec=GOLD, lw=3.4, alpha=q * a, zorder=4))
    # the headers, each a copy that left the big window
    for t0, g_, col, (hx, hy) in lit:
        u = at(t, t0 + 0.30, 0.55)
        if u > 0:
            v = between(u, BIG, (hx, hy) + TH)
            patch(ax, *v, [(lambda x, y, g_=g_: member(g_, x, y), col, 1.35, 1.0)], a=a * u, base=0.5, frame=1.0, fcol=col, z=5)
    for u0, g_, col, (hx, hy) in ((tl, g, C2, HEAD2[i0]), (tl + 0.6, k, C3, HEAD3[j0])):                  # one of each is laid on the big window
        u = at(t, u0, 0.75)
        if 0 < u < 1:
            v = between(u, (hx, hy) + TH, BIG)
            patch(ax, *v, [(lambda x, y, g_=g_: member(g_, x, y), col, 1.35, 1.0)], a=a * (1 - 0.6 * u), base=0, frame=1 - u, fcol=col, z=6)
    # the numbers of the two families
    lab(ax, 1.95, 3.5, '2', a * at(t, t2, 0.6), C2, 40)
    lab(ax, 4.65, 7.42, '3', a * at(t, t3, 0.6), C3, 40)
    # the other eleven
    m = 0
    for i, j in itertools.product(range(3), range(4)):
        if (i, j) == PAIR:
            continue
        q = at(t, B.s(2) + 0.35 + 0.2 * m, 0.5)
        m += 1
        if q <= 0:
            continue
        g_, k_ = L2[i], L3[j]
        x, y = HEAD3[j][0], HEAD2[i][1]
        r = lerp(0.75, 1.0, q)
        f = 1 - at(t, B.s(2) + 0.35 + 0.2 * m + 0.35, 0.5)
        patch(ax, x, y, TH[0] * r, TH[1] * r, TH[2] * r, [(lambda x_, y_: member(g_, x_, y_), C2, 1.2, 0.25 + 0.6 * f), (lambda x_, y_: member(k_, x_, y_), C3, 0.9, 0.3 + 0.6 * f),
                                                          (lambda x_, y_: member(g_, x_, y_) & member(k_, x_, y_), GOLD, 1.55, 1.0)], a=a * q, base=0.35, frame=1.0, fcol=GOLD)
        for (hx, hy), col in ((HEAD2[i], C2), (HEAD3[j], C3)):
            if f > 0.05 and q > 0.1:
                ax.plot([hx, x], [hy, y], color=col, lw=2.2, alpha=0.5 * f * q * a, zorder=2)


def scene_walk(ax, t, B):
    """Beat 2, on the pair's own grid. First a walk along a row that is in neither: every mix of two and three once, so the overlap is six times
    as sparse. Then why the pair is the only one: a blue step taken three times lands on gold, a pink one taken twice, and nothing else does."""
    tw, tm = cue(B, 2, 'Walk along'), cue(B, 2, 'and each mix')
    tb, tp = tw + 0.75, tw + 1.25
    tg, t3, tk, te = cue(B, 2, 'And gold'), cue(B, 2, 'three blue') - 0.1, cue(B, 2, 'or two pink'), cue(B, 2, 'Different')
    a = at(t, tw - 0.1, 0.8) * (1 - at(t, B.s(3) - 0.1, 0.7))
    if a <= 0:
        return
    g, h = L2[PAIR[0]], L3[PAIR[1]]
    both = lambda x, y: member(g, x, y) & member(h, x, y)
    wide = at(t, tg - 0.3, 1.1)
    s = 0.70
    cx, cy = lerp(5.30, 8.0, wide), 4.5
    X = lambda x, y: (cx + s * x, cy + s * y)
    f = 1 - at(t, tg - 0.2, 0.7)                             # the two families: there, then gone but for the gold, then back
    again = at(t, te - 0.1, 0.7)
    fam = max(0.55 * f, 0.95 * again)
    patch(ax, cx, cy, lerp(8.4, 14.0, wide) + 0.02, 7.02, s, [(lambda x, y: member(g, x, y), C2, 1.35, fam), (lambda x, y: member(h, x, y), C3, 1.05, fam),
                                                              (both, GOLD, 1.75, 1.0)], a=a, base=0.7)
    if f > 0:                                                # the row, its hops and the walker
        r_ = f * a
        ax.plot(*zip(X(-6.4, 0), X(6.4, 0)), color=WHITE, lw=1.4, alpha=0.5 * r_, zorder=2)
        q = at(t, tw + 0.5, 0.5) * (1 - at(t, tb - 0.1, 0.4))
        arrow(ax, *X(0, 0), *X(1, 0), a=r_ * q, color=WHITE, lw=4, head=22, zorder=6)
        ax.add_patch(mp.Circle(X(1, 0), 0.24, fill=False, ec=WHITE, lw=2.6, alpha=r_ * q, zorder=6))
        for n, col, t0, sg in ((2, C2, tb, 1), (3, C3, tp, -1)):
            for m in range(12 // n):                         # hops of two above, of three below
                u = at(t, t0 + 0.05 + 0.16 * m, 0.35)
                if u > 0:
                    th = np.linspace(math.pi, math.pi * (1 - u), 40)
                    (x0, y0), rad = X(-6 + n * m + n / 2, 0), s * n / 2
                    ax.plot(x0 + rad * np.cos(th), y0 + sg * 0.95 * rad * np.sin(th), color=col, lw=4, alpha=r_, zorder=3.5, solid_capstyle='round')
        qb = at(t, tm - 0.6, 0.6) * r_
        walk = min(6.0, max(0.0, (t - tm + 0.1) / max(0.1, tg - tm - 0.4) * 6.0))
        bx, by, W, H = 11.78, 4.95, 1.32, 1.12               # the board of mixes
        for r in range(2):
            lab(ax, bx - 0.78, by - r * H, ('on blue', '+1')[r], qb, C2, 22, ha='right')
        for c in range(3):
            lab(ax, bx + c * W, by + 0.84, ('on pink', '+1', '+2')[c], qb, C3, 22)
        for r, c in itertools.product(range(2), range(3)):
            k = next(k for k in range(6) if k % 2 == r and k % 3 == c)
            v = min(1.0, max(0.0, walk - k + 0.35) * 3)
            col = GOLD if k == 0 else WHITE
            ax.add_patch(mp.FancyBboxPatch((bx + c * W - 0.58, by - r * H - 0.46), 1.16, 0.92, boxstyle='round,pad=0,rounding_size=0.12',
                                           fc=mix('#141925', mix(BG, col, 0.42), v), ec=mix(DIM, col, v), lw=2, alpha=qb, zorder=2))
            lab(ax, bx + c * W, by - r * H, str(k), qb * v, col, 26)
        k0 = int(min(5, walk)) if walk < 6 else 6
        u = ease(min(1, (walk - k0) * 1.6)) if walk < 6 else 0.0
        wx, wy = X(k0 + u, 0)
        glowdot(ax, wx, wy + 0.25 * math.sin(math.pi * u), WHITE, qb, ms=13, zorder=7)
        lab(ax, wx, wy + 1.05, str(k0 + (u > 0.5)), qb, WHITE, 24)
    for t0, n, col, steps_ in ((t3, 3, C2, ((2, -1), (-2, 1), (0, 1))), (tk, 2, C3, ((1, 2), (-1, -2), (5, 1), (-5, -1)))):
        for v in steps_:                                     # one step, taken again and again from a gold point
            for m in range(n):
                u = at(t, t0 + 0.15 + (0.62 if n == 3 else 0.55) * m, 0.5)
                if u > 0:
                    p, q_ = X(m * v[0], m * v[1]), X((m + 1) * v[0], (m + 1) * v[1])
                    e = (lerp(p[0], q_[0], u), lerp(p[1], q_[1], u))
                    arrow(ax, *p, *e, a=a, color=col, lw=4, head=20, zorder=6)
                    if m < n - 1:
                        glowdot(ax, *q_, col, a * at(u, 0.7, 0.3), ms=13, r=2, zorder=6.2)
            hit = t - t0 - 0.15 - (0.62 if n == 3 else 0.55) * (n - 1) - 0.4
            if hit > 0:
                ax.add_patch(mp.Circle(X(n * v[0], n * v[1]), 0.24 + 0.30 * math.exp(-3 * hit), fill=False, ec=GOLD, lw=3.6, alpha=a * min(1, 4 * hit), zorder=6.4))
            if t > te - 0.2:                                 # the same steps again, light running out along them
                g = ((t - te + 0.2) / 1.5) % 1.0
                e = X(n * v[0] * g, n * v[1] * g)
                glowdot(ax, *e, WHITE, a * at(t, te - 0.2, 0.3) * math.sin(math.pi * g) ** 0.5, ms=11, r=2, zorder=6.6)
    glowdot(ax, *X(0, 0), GOLD, a * wide, ms=17, zorder=6.5)


# --------------------------------------------------------------------------------------------------------- the sum is a box

def sigma1(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


@lru_cache(maxsize=None)
def tower(p, k):
    """The share of the k-th floor of prime p in plain counting: (1 + p + ... + p^k) p^(-k W0)."""
    return sum(p ** j for j in range(k + 1)) * p ** (-k * W0)


KS = {2: 9, 3: 6, 5: 4}


@lru_cache(maxsize=None)
def edges(p):
    return np.concatenate([[0], np.cumsum([tower(p, k) for k in range(KS[p])])])


def cell_col(i, j, k=0):
    c = '#46557a' if i == j == 0 else C2 if j == 0 else C3 if i == 0 else GOLD
    c = mix(BG, c, 0.80 - 0.07 * min(4, i + j))
    return c if k == 0 else mix(c, C5, 0.62)


def scene_box(ax, t, B):
    """Beat 3: bars (what all the grids of one sparseness add), then the same areas as a rectangle, then a box."""
    a = at(t, B.s(3) + 0.1, 0.7)
    end = at(t, B.s(4) - 0.1, 0.8)
    if a <= 0 or end >= 1:
        return
    t2, t3, ta, t5 = cue(B, 3, 'Put the twos'), cue(B, 3, 'and the threes'), cue(B, 3, 'and the sum is'), cue(B, 3, 'Bring in')
    tone, teu = cue(B, 3, 'one side for'), cue(B, 3, "That's Euler")
    bw, H = 0.76, 4.6                                        # a bar's width; height of the bar of the grid itself
    x0, y0 = 8 - 3.05 * edges(2)[-1] / 2, 1.75
    turn = at(t, t5, 1.5)
    wt = W0 * at(t, cue(B, 3, 'the sparse') - 0.1, 1.2)      # the exponent of the weight: from nought, where every grid counts the same
    tall = max(sigma1(n) * n ** -wt for n in range(1, 17))
    press = lambda n: sigma1(n) * n ** -wt / tall * n ** W0 / sigma1(n)              # height now, over the height it ends with
    # the bars that wait: everything with another prime in it
    for n in range(1, 17):
        m = n
        for p in (2, 3):
            while m % p == 0:
                m //= p
        q = a * at(t, B.s(3) + 0.1 + 0.03 * n, 0.5)
        X = 1.70 + 0.84 * (n - 1)
        if m > 1:
            f = q * (1 - at(t, ta, 0.8))
            ax.add_patch(mp.Rectangle((X - bw / 2, 1.75), bw, sigma1(n) * n ** -W0 * H * press(n) * at(t, B.s(3) + 0.03 * n, 0.7), fc='#39415a', ec='none', alpha=0.9 * f, zorder=2))
        lab(ax, X, 1.40, str(n), q * (1 - at(t, t2, 0.6)), GREY, 24)
    lab(ax, 9.9, 6.6, 'how much all the grids\nof each sparseness add', a * at(t, cue(B, 3, 'the sparse') + 0.3, 0.6) * (1 - at(t, t2 + 0.2, 0.6)), GREY, 24)
    if turn <= 0:
        for i, j in itertools.product(range(KS[2]), range(KS[3])):
            n = 2 ** i * 3 ** j
            t0 = t2 - 0.3 + 0.24 * i if j == 0 else t3 + 0.15 + 0.18 * j if i == 0 else ta - 0.7 + 0.05 * (i + 2 * j)
            u = at(t, t0, 0.9)
            q = a * (at(t, B.s(3) + 0.1 + 0.03 * n, 0.5) if n <= 16 else u)
            if q <= 0:
                continue
            U = lerp(math.sqrt(bw * H), 3.05, u)             # world units per unit of the towers: the area stays, up to one zoom
            area = tower(2, i) * tower(3, j) * U * U
            w1, h1 = tower(2, i) * U, tower(3, j) * U
            w = bw * (w1 / bw) ** u
            h = area / w * (lerp(press(n) * at(t, B.s(3) + 0.03 * n, 0.7), 1.0, u) if n <= 16 else 1.0)
            xb, yb = 1.70 + 0.84 * (min(n, 19) - 1) - bw / 2, 1.75
            x1, y1 = x0 + edges(2)[i] * 3.05, y0 + edges(3)[j] * 3.05
            x, y = lerp(xb, x1, u), lerp(yb, y1, u) + 0.8 * math.sin(math.pi * u)
            ax.add_patch(mp.Rectangle((x, y), w, h, fc=cell_col(i, j), ec=BG, lw=1.4 if min(w, h) > 0.12 else 0.4, alpha=q, zorder=3 + 0.01 * (u < 1) if u > 0 else 2))
            if min(w1, h1) > 0.6:
                lab(ax, x + w / 2, y + h / 2, str(n), q * u, WHITE, 26)
    else:
        big_box(ax, t, B, turn, (1 - end), at(t, t5 + 0.5, 1.6))
    k2, k3 = at(t, t2 + 0.5, 0.8), at(t, t3 + 0.5, 0.8)
    f = 1 - at(t, t5 - 0.1, 0.5)
    if f > 0:
        wx, wy = edges(2)[-1] * 3.05, edges(3)[-1] * 3.05
        ax.plot([x0, x0 + wx * k2], [y0 - 0.16] * 2, color=C2, lw=6, alpha=f * k2, zorder=5, solid_capstyle='butt')
        ax.plot([x0 - 0.16] * 2, [y0, y0 + wy * k3], color=C3, lw=6, alpha=f * k3, zorder=5, solid_capstyle='butt')
        lab(ax, x0 + wx / 2, y0 - 0.55, 'two, again and again', f * k2, C2, 22)
        lab(ax, x0 - 0.5, y0 + wy / 2, 'three', f * k3, C3, 22, rotation=90)
    # the product: the sides laid out, more to come
    pr = at(t, tone - 0.1, 0.8) * (1 - end)
    if pr > 0:
        x = 1.6
        for p, col in ((2, C2), (3, C3), (5, C5), (7, GREY), (11, GREY), (13, GREY)):
            L = 1.15 / ((1 - p ** -W0) * (1 - p ** (1 - W0)))
            q = pr * at(t, tone + 0.28 * (0, 1, 2, 4.5, 5, 5.5)[(2, 3, 5, 7, 11, 13).index(p)], 0.5)
            side(ax, x, 1.2, L, p, col, q)
            lab(ax, x + L / 2, 1.62, str(p), q, col, 22)
            lab(ax, x + L + 0.28, 1.2, r'$\times$', q, WHITE, 26)
            x += L + 0.56
        lab(ax, x + 0.1, 1.2, r'$\cdots$', pr * at(t, tone + 1.7, 0.5), WHITE, 26, ha='left')
    lab(ax, 15.2, 8.2, 'Euler, 1737', at(t, teu, 0.6) * (1 - end), GREY, 22, ha='right')


def side(ax, x, y, L, p, col, a, th=0.24):
    """One side of the box, its floors marked."""
    if a <= 0:
        return
    tot, s, k = 1 / ((1 - p ** -W0) * (1 - p ** (1 - W0))), 0.0, 0
    while k < 8:
        w = sum(p ** j for j in range(k + 1)) * p ** (-k * W0) / tot * L
        ax.add_patch(mp.Rectangle((x + s, y - th / 2), w, th, fc=mix(BG, col, 0.9 - 0.17 * min(k, 4)), ec=BG, lw=1, alpha=a, zorder=5))
        s += w
        k += 1


def big_box(ax, t, B, turn, a, depth):
    """The box: its front is the rectangle, its depth the tower of five. Only the three faces in sight, cut into their cells."""
    ex, ey = edges(2), edges(3)
    ez = edges(5) * depth
    yaw, pitch = -0.62 * turn - 0.10 * math.sin(0.5 * (t - cue(B, 3, 'Bring in'))) * turn, 0.42 * turn
    R = rot3(yaw, pitch)
    c = np.array([ex[-1] / 2, ey[-1] / 2, -ez[-1] / 2 * turn])
    sc = lerp(3.05, 2.35, turn)
    y0 = lerp(1.75 + ey[-1] * 3.05 / 2, 4.85, turn)

    def P(p):
        q = (np.asarray(p, float) - c) @ R.T
        return np.array([8 + sc * q[..., 0], y0 + sc * q[..., 1]]).T
    lit = lambda nrm: 0.62 + 0.38 * abs((R @ np.array(nrm, float)) @ np.array([-0.35, 0.72, 0.60]))
    quads, cols = [], []
    for i, j in itertools.product(range(KS[2]), range(KS[3])):
        quads.append(P([(ex[i], ey[j], 0), (ex[i + 1], ey[j], 0), (ex[i + 1], ey[j + 1], 0), (ex[i], ey[j + 1], 0)]))
        cols.append(np.clip(rgb(cell_col(i, j)) * lit((0, 0, 1)), 0, 1))
    for i, k in itertools.product(range(KS[2]), range(KS[5])):
        quads.append(P([(ex[i], ey[-1], -ez[k]), (ex[i + 1], ey[-1], -ez[k]), (ex[i + 1], ey[-1], -ez[k + 1]), (ex[i], ey[-1], -ez[k + 1])]))
        cols.append(np.clip(rgb(cell_col(i, KS[3] - 1, k)) * lit((0, 1, 0)) * 1.25, 0, 1))
    xs = ex[0] if yaw > 0 else ex[-1]
    for j, k in itertools.product(range(KS[3]), range(KS[5])):
        quads.append(P([(xs, ey[j], -ez[k]), (xs, ey[j + 1], -ez[k]), (xs, ey[j + 1], -ez[k + 1]), (xs, ey[j], -ez[k + 1])]))
        cols.append(np.clip(rgb(cell_col(KS[2] - 1, j, k)) * lit((1, 0, 0)), 0, 1))
    ax.add_collection(PolyCollection(quads, facecolors=np.array(cols), edgecolors=BG, linewidths=0.9, alpha=a, zorder=3))
    tone = cue(B, 3, 'one side for')
    ends = [((0, 0, 0), (ex[-1], 0, 0), C2), ((0, 0, 0), (0, ey[-1], 0), C3), ((xs, 0, 0), (xs, 0, -ez[-1]), C5)]
    for m, (p, q, col) in enumerate(ends):
        e = P([p, q])
        f = max(1 - 0.3 * m, 1) * a * (turn if m == 2 else 1)
        pulse = math.exp(-((t - tone - 0.3 * m - 0.4) / 0.35) ** 2)
        glow(ax, e[:, 0], e[:, 1], col, f, lw=5 + 5 * pulse, r=2, zorder=5)
    for i, j in ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)):
        q = P([((ex[i] + ex[i + 1]) / 2, (ey[j] + ey[j + 1]) / 2, 0)])[0]
        lab(ax, q[0], q[1], str(2 ** i * 3 ** j), a, WHITE, 24 if i < 2 and j == 0 else 20)
    for p, dx, dy, s_, col, f in (((ex[-1] / 2, 0, 0), -0.25, -0.42, '2', C2, 1.0), ((0, ey[-1] / 2, 0), -0.42, 0, '3', C3, 1.0),
                                  ((xs, 0, -ez[-1] / 2), 0.35, -0.38, '5', C5, at(depth, 0.7, 0.3))):
        q = P([p])[0]
        lab(ax, q[0] + dx, q[1] + dy, s_, a * f * turn, col, 30)


# ------------------------------------------------------------------------------------------------------- one side: the tower

FLOOR_Y = (7.75, 6.13, 4.51, 2.89)


def scene_tower(ax, t, B):
    """Beat 4: down by two and by two again. Nine roads, seven grids: three roads meet on the doubled grid, two are taken back."""
    a = at(t, B.s(4) - 0.1, 0.7) * (1 - at(t, B.s(5) - 0.3, 0.7))
    if a <= 0:
        return
    t1, t2, tm = cue(B, 4, 'and there the') + 0.2, cue(B, 4, 'go down') + 0.4, cue(B, 4, 'three of the nine')
    tk, tf, tq = cue(B, 4, 'Take back'), cue(B, 4, 'the extra ones') + 0.5, cue(B, 4, 'and the tower')
    ts = cue(B, 4, 'One prime')
    # the side opens: each of its pieces becomes a floor
    op = at(t, ts - 0.2, 1.2)
    L = 1.15 * edges(2)[-1] * 3
    s = 0.0
    for k in range(4):
        w = tower(2, k) / edges(2)[-1] * L
        h1 = 1.32
        r = between(op, (4.6 + s, 4.5 - 0.35, w, 0.7), (0.75, FLOOR_Y[k] - h1 / 2, 10.6, h1))
        s += w
        ax.add_patch(mp.FancyBboxPatch((r[0], r[1]), r[2], r[3], boxstyle='round,pad=0,rounding_size=0.10', fc=mix(BG, C2, lerp(0.85 - 0.17 * k, 0.09, op)), ec='none', alpha=a,
                                       zorder=1))
    for k, s_ in enumerate((r'$2$', r'$2\cdot 2$', r'$2\cdot 2\cdot 2$')):
        t0 = cue(B, 4, 'again and again') + 0.4 * k - 0.3
        lab(ax, 6.05, FLOOR_Y[k + 1], s_, a * at(t, t0, 0.4) * (1 - at(t, (t1 + 0.1, t2 + 0.1, tf - 0.3)[k], 0.35)), C2, 34)
    x1 = [2.35, 6.05, 9.75]
    x2 = [6.05 + 1.48 * (j - 3) for j in range(7)]
    top = at(t, ts + 0.6, 0.6) * a
    patch(ax, 6.05, FLOOR_Y[0], 1.2, 1.2, 0.175, [(lambda x, y: x == x, WHITE, 0.9, 1.0)], a=top, base=0.0, frame=1.0, fcol=WHITE)
    # first floor
    for i in range(3):
        u = at(t, t1 + 0.1 + 0.14 * i, 0.55)
        if u > 0:
            ax.plot([6.05, lerp(6.05, x1[i], u)], [FLOOR_Y[0] - 0.61, lerp(FLOOR_Y[0] - 0.61, FLOOR_Y[1] + 0.61, u)], color=C2, lw=3, alpha=a, zorder=2)
        patch(ax, x1[i], FLOOR_Y[1], 1.2, 1.2, 0.175, [(lambda x, y, i=i: member(L2[i], x, y), C2, 1.25, 1.0)], a=a * at(t, t1 + 0.45 + 0.14 * i, 0.4), base=0.35, frame=1.0,
              fcol=C2)
    # nine roads
    back = at(t, tk + 0.1, 0.9)
    meet = at(t, tm, 0.5)
    for m, (i, j) in enumerate(road_list()):
        u = at(t, t2 + 0.05 + 0.06 * m, 0.55)
        if u <= 0:
            continue
        p, q = np.array([x1[i], FLOOR_Y[1] - 0.61]), np.array([x2[j], FLOOR_Y[2] + 0.61])
        gone = j == 3 and i != 1
        col = mix(C2, GOLD, meet) if j == 3 else C2
        if gone and back > 0:
            col = RED
            u = 1 - back
        e = p + (q - p) * u
        al = a if j == 3 else a * lerp(1.0, 0.45, meet)
        if u > 0:
            ax.plot([p[0], e[0]], [p[1], e[1]], color=col, lw=4.5 if j == 3 and meet > 0 else 2.6, alpha=al, zorder=2.5 if j == 3 else 2)
    for j in range(7):
        u = at(t, t2 + 0.45 + 0.06 * j, 0.4)
        hit = meet if j == 3 else 0.0
        patch(ax, x2[j], FLOOR_Y[2], 1.2, 1.2, 0.175, [(lambda x, y, j=j: member(FOUR[j], x, y), GOLD if j == 3 else C2, 1.35, 1.0)], a=a * u, base=0.35, frame=1.0,
              fcol=mix(C2, GOLD, hit) if j == 3 else C2)
        if hit > 0:
            ax.add_patch(mp.FancyBboxPatch((x2[3] - 0.66, FLOOR_Y[2] - 0.66), 1.32, 1.32, boxstyle='round,pad=0,rounding_size=0.14', fill=False, ec=GOLD, lw=4,
                                           alpha=a * hit, zorder=4))
    run = (t - t2 - 1.1) / 1.25
    if run > 0:                                              # light down every road that counts: three arrive on one grid, and after that one
        g = run % 1.0
        for i, j in road_list():
            if j == 3 and i != 1 and back > 0:
                continue
            p, q = np.array([x1[i], FLOOR_Y[1] - 0.61]), np.array([x2[j], FLOOR_Y[2] + 0.61])
            e = p + (q - p) * g
            glowdot(ax, *e, mix(WHITE, GOLD, meet) if j == 3 else WHITE, a * math.sin(math.pi * g) ** 0.5 * (1.0 if j == 3 else lerp(1.0, 0.45, meet)), ms=9, r=2, zorder=5)
    # the third floor: seven of its fifteen, in a wider window
    for j, g in enumerate(EIGHTS):
        patch(ax, 1.50 + 1.38 * j, FLOOR_Y[3], 1.2, 1.2, 0.138, [(lambda x, y, g=g: member(g, x, y), C2, 1.7, 1.0)], a=a * at(t, tf + 0.08 * j, 0.4), base=0.5, frame=1.0,
              fcol=C2)
    lab(ax, 10.82, FLOOR_Y[3], r'$\cdots$', a * at(t, tf + 0.6, 0.4), C2, 30)
    # the count of each floor
    rows = [(0, [('1', WHITE)], ts + 0.8), (1, [('3', C2)], t1 + 0.8), (2, [(r'$3\cdot 3$', C2)], t2 + 0.9), (3, [(r'$3\cdot 7$', C2)], tf + 0.3)]
    for k, parts, t0 in rows:
        lab(ax, 11.75, FLOOR_Y[k], parts[0][0], a * at(t, t0, 0.5), parts[0][1], 30, ha='left')
    for k, sub, tot, t0 in ((2, r'$-\;2$', '7', tk + 0.6), (3, r'$-\;2\cdot 3$', '15', tf + 0.9)):
        lab(ax, 12.75, FLOOR_Y[k], sub, a * at(t, t0, 0.5), RED, 30, ha='left')
        lab(ax, 14.25, FLOOR_Y[k], r'$=\;$' + tot, a * at(t, t0 + 0.4, 0.5), WHITE, 30, ha='left')
    # the four counts come down into one sum, and the sum is one over the quadratic
    parts = [(r'$1$', WHITE), (r'$+$', WHITE), (r'$3x$', C2), (r'$+$', WHITE), (r'$7x^2$', WHITE), (r'$+$', WHITE), (r'$15x^3$', WHITE), (r'$+\cdots\;=$', WHITE), (r'$1$', WHITE),
             (r'$/$', WHITE), (r'$($', WHITE), (r'$1$', WHITE), (r'$-$', WHITE), (r'$3x$', C2), (r'$+$', WHITE), (r'$2x^2$', RED), (r'$)$', WHITE)]
    if t > tq - 0.3:
        xs = places(ax, 8.0, parts, 32, 0.08)
        to = cue(B, 4, 'one over')
        for m, ((s_, c), x) in enumerate(zip(parts, xs)):
            k = {0: 0, 2: 1, 4: 2, 6: 3}.get(m)
            if k is not None:
                u = at(t, tq - 0.2 + 0.24 * k, 0.8)
                fx, fy = (12.0, 12.0, 14.9, 14.9)[k], FLOOR_Y[k]
                lab(ax, lerp(fx, x, u), lerp(fy, 1.45, u) + 0.5 * math.sin(math.pi * u), s_, a * min(1.0, 3 * u), mix(YELLOW, c, u), 32)
            else:
                lab(ax, x, 1.45, s_, a * at(t, tq + 0.5 + 0.12 * m if m < 8 else to - 0.1 + 0.07 * (m - 8), 0.4), c, 32)


def places(ax, x, parts, size, gap):
    """The middle of each piece of a line of mathtext centred at x."""
    rend, inv = ax.figure.canvas.get_renderer(), ax.transData.inverted()
    ws = []
    for s, _ in parts:
        tt = ax.text(0, 0, s, fontsize=size, alpha=0)
        bb = tt.get_window_extent(rend)
        ws.append(inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0])
        tt.remove()
    left = x - (sum(ws) + gap * (len(ws) - 1)) / 2
    return [left + sum(ws[:k]) + gap * k + ws[k] / 2 for k in range(len(ws))]


# ------------------------------------------------------------------------------------------------------- the hole of a prime

def medal(ax, x, y, R, v, a, t, k=0, ms=10, p=None, dark=1.0):
    """The dial of one prime: v = (sum of the roots) / root q. The yellow ring is the edge. Outside it two horizons, gold and blue, drawn by their
    exponent (far end: exponents one and zero); inside it the pair of roots on the ring. The far end is v = root q + 1 / root q."""
    if a <= 0.004:
        return
    th = np.linspace(0, 2 * math.pi, 70)
    if v >= 2:
        u = v - 2                                            # already the exponent's offset, from 0 at the edge to 1 at the far end
        rp, rm = R * 1.62 ** u, R * 1.62 ** -u
        ax.add_patch(mp.Circle((x, y), rp, fc='#04050a', ec='none', alpha=a * dark, zorder=3))
        near = 1 - ease(u / 0.35)                            # at the edge the two are one, on the ring
        cg, cb = mix(GOLD, YELLOW, near), mix(C2, YELLOW, near)
        ax.plot(x + rp * np.cos(th), y + rp * np.sin(th), color=cg, lw=0.26 * ms, alpha=a, zorder=3.4)
        ax.plot(x + rm * np.cos(th), y + rm * np.sin(th), color=cb, lw=0.26 * ms, alpha=a, zorder=3.4)
        ax.plot(x + R * np.cos(th), y + R * np.sin(th), color=YELLOW, lw=1.2, ls=(0, (3, 4)), alpha=0.45 * a, zorder=3.3)
        for j in range(3):                                   # space dragged round it
            g = 1.3 * t + 2 * math.pi * j / 3 + 0.7 * k
            w = np.linspace(g - 0.8, g, 16)
            ax.plot(x + 1.17 * rp * np.cos(w), y + 1.17 * rp * np.sin(w), color=PURPLE, lw=0.2 * ms, alpha=0.75 * a, zorder=3.2)
        dots = ((x + rm, y, C2), (x + rp, y, GOLD))
    else:
        ax.plot(x + R * np.cos(th), y + R * np.sin(th), color=YELLOW, lw=0.24 * ms, alpha=a, zorder=3.3)
        g = math.acos(max(-1, v / 2))
        dots = ((x + R * math.cos(g), y - R * math.sin(g), C2), (x + R * math.cos(g), y + R * math.sin(g), GOLD))
    for X, Y, c in dots:
        glowdot(ax, X, Y, c, a, ms=ms, r=2, zorder=4)


@lru_cache(maxsize=None)
def trace37(p):
    """p + 1 less the number of points of y^2 + y = x^3 - x modulo p, counted."""
    x = np.arange(p, dtype=np.int64)
    c = np.bincount((x * x + x) % p, minlength=p)
    return p - int(c[(x * x % p * x - x) % p].sum())


ROW_X = [1.35 + 2.06 * i for i in range(7)]
HOLE_R = [0.80 * math.hypot(1 + 1 / p, p ** -0.5) for p in SEVEN[:5]]                 # half the width of each hole's shell, its horizon being 1
HOLE_X = [0.75 + 2 * sum(HOLE_R[:k]) + HOLE_R[k] + 0.62 * k for k in range(5)]
A2, HOR = 1.25, (2.5, 0.5)                                   # five: mass 6/4, spin squared 5/4; the horizons


def scene_hole(fig, ax, t, B):
    """Beat 5: the tower of five against the distance r = 1/(2x); it blows up at the outer horizon. Then one hole for each prime."""
    from sec.p3_kerr import draw_hole
    a0 = at(t, B.s(5) - 0.3, 0.8)
    tr, tb = cue(B, 5, 'For the prime'), cue(B, 5, 'Each prime')
    t1, t2 = cue(B, 5, 'the first') + 0.1, cue(B, 5, 'and its formula') + 0.3
    out = 1 - at(t, tb - 0.3, 0.8)
    a = a0 * out
    if a > 0:
        x0, y0, sx, rmax, top = 1.1, 1.75, 1.72, 4.9, 7.6
        X = lambda r: x0 + sx * np.asarray(r, float)
        D = lambda r: r * r - 3 * r + A2
        T = lambda r: r * r / D(r)                           # 1 / (1 - 6x + 5x^2) at x = 1/(2r)
        ax.plot([x0, X(rmax) + 0.2], [y0, y0], color=GREY, lw=2, alpha=a, zorder=2)
        r = np.linspace(0, rmax, 500)
        Y = y0 + 0.62 * D(r)
        ax.plot(X(r)[Y < top], Y[Y < top], color=GREEN, lw=2.6, alpha=0.75 * a, zorder=2.5)                    # the curve of p3_kerr
        kT = 0.62
        go = keyed(t, [(B.s(5) - 0.2, 4.7), (t1 + 0.9, 2.515)])
        r1 = np.linspace(4.7, go, 300)
        Y = y0 + kT * T(r1)
        k = Y < top + 0.2
        glow(ax, X(r1)[k], Y[k], WHITE, a, lw=3.6, r=2, zorder=4)
        in_ = at(t, t2, 0.9)   # the formula goes on; the sum has stopped
        r2 = np.linspace(0.02, 0.495, 200)
        Y = y0 + kT * T(r2)
        k = Y < top + 0.2
        ax.plot(X(r2)[k], Y[k], color=WHITE, lw=2.8, ls=(0, (4, 3)), alpha=a * in_, zorder=4)
        for h, c, q in ((2.5, GOLD, at(t, t1 + 0.4, 0.4)), (0.5, C2, in_)):
            glow(ax, [X(h)] * 2, [y0, top + 0.1], c, a * q, lw=2.6, r=3, zorder=3)
            glowdot(ax, X(h), y0, c, a * a0, ms=14)
        # the floors at the probe
        x, s = 1 / (2 * go), 0.0
        for k in range(60):
            h = kT * sum(5 ** j for j in range(k + 1)) * x ** k
            if y0 + s > top or h < 0.004:
                break
            hh = min(h, top - y0 - s)
            ax.add_patch(mp.Rectangle((X(go) + 0.06, y0 + s), 0.62, hh, fc=mix(BG, C5, 0.85 if k % 2 else 0.6), ec=BG, lw=1, alpha=a * (1 - 0.65 * in_), zorder=3.5))
            s += h
        lab(ax, X(4.2), y0 + 0.75, 'the tower', a * at(t, B.s(5) + 0.3, 0.6), WHITE, 24)
        arrow(ax, X(4.9), y0 - 0.45, X(2.75), y0 - 0.45, a * at(t, B.s(5) + 0.2, 0.6), GREY, lw=2)
        lab(ax, X(3.85), y0 - 0.85, 'sparse ones count for more', a * at(t, B.s(5) + 0.2, 0.6), GREY, 22)
        formula(ax, 6.3, 8.3, [(r'$1$', WHITE), (r'$/$', WHITE), (r'$($', WHITE), (r'$1$', WHITE), (r'$-$', WHITE), (r'$6x$', C5), (r'$+$', WHITE), (r'$5x^2$', RED), (r'$)$', WHITE)], a=a, size=30,
                gap=0.10)
        q = at(t, tr - 0.2, 1.2)
        if q > 0:
            draw_hole(ax, 1.5, math.sqrt(A2), 12.4, 4.55, 0.76, t, al=(a0 if t < tb - 0.2 else 0.0) * at(t, tr - 0.2, 0.5), sweep=q, dust=at(t, tr + 0.8, 0.8), shell=at(t, tr + 0.4, 0.8))
            lab(ax, 12.4, 7.55, 'the hole of the prime five', a * at(t, tr + 0.4, 0.6), WHITE, 24)
    # one for each prime, multiplied
    if t > tb - 0.2:                                         # size of each: its outer horizon; mass (p + 1)/2p, spin 1/root p in that unit
        gone = at(t, B.s(6) - 0.3, 0.6)
        for k, p in enumerate(SEVEN[:5]):
            t0 = tb + 0.24 * abs(k - 2)
            q = at(t, t0 - 0.1, 0.6)
            x, y, sc = HOLE_X[k], 4.85, 0.80
            if k == 2:                                       # the hole of five comes down from its place in the picture before
                u = at(t, tb - 0.2, 0.9)
                x, y, sc = lerp(12.4, x, u), lerp(4.55, y, u), lerp(0.76 * 2.5, sc, u)
                q = 1.0
            x, y, sc = lerp(x, ROW_X[k], gone), lerp(y, 4.5, gone), lerp(sc, 0.62, gone)
            if q * (1 - gone) > 0:
                draw_hole(ax, (p + 1) / (2 * p), p ** -0.5, x, y, sc, t, al=q * (1 - gone), dust=0.0, shell=0.8, rate=4.0)
                lab(ax, x, 3.05, str(p), (at(t, tb + 0.4, 0.5) if k == 2 else q) * (1 - gone), WHITE, 32)
                lab(ax, HOLE_X[k] + HOLE_R[k] + (0.31 if k < 4 else 0.62), 4.85, r'$\times$' if k < 4 else r'$\times\;\cdots$', (1 - gone) * at(t, cue(B, 5, 'multiply') - 0.3 + 0.12 * k, 0.4),
                    WHITE, 34)


def row(ax, t, y, a, vs):
    """The dials of the first seven primes, multiplied; vs in the scale of `medal`: up to 2 the sum of the roots over root q, from 2 on the exponent."""
    for k, (x, p) in enumerate(zip(ROW_X, SEVEN)):
        medal(ax, x, y, 0.42, vs[k], a, t, k, ms=11)
        lab(ax, x, y - 1.10, str(p), a, WHITE, 24)
        lab(ax, x + (1.03 if k < 6 else 1.35), y, r'$\times$' if k < 6 else r'$\times\;\cdots$', a, WHITE, 24)


def scene_dials(fig, ax, t, B):
    """Beat 6: change what is added up; only the settings of the dials change."""
    tq = cue(B, 7, 'Take a single') - 1.0                    # it stays for the question
    if t < B.s(6) - 0.05 or t > tq + 0.8:
        return
    a = (1 - at(t, tq, 0.7)) * at(t, B.s(6) + 0.1, 0.5)
    tc, te, tk, tn = cue(B, 6, 'Plain'), cue(B, 6, 'or the shells'), cue(B, 6, 'A curve'), cue(B, 6, 'A note')
    y = lerp(4.5, 2.45, at(t, B.s(6) + 0.2, 1.0))
    d = D()
    e, n = [trace37(p) / math.sqrt(p) for p in SEVEN], [float(d['cn'][p - 1]) for p in SEVEN]
    vs = []
    for k in range(7):                                       # down the axis to the edge, then round the ring
        u = (t - tk - 0.0 - 0.05 * k) / 1.5
        v = 3.0 - ease(u / 0.45) if u < 0.45 else 2 + (e[k] - 2) * ease((u - 0.45) / 0.55)
        vs.append(lerp(v, n[k], at(t, tn + 0.0 + 0.05 * k, 1.2)) if t > tn else v)
    row(ax, t, y, a, vs)
    c1 = at(t, B.s(6) + 0.6, 0.7) * (1 - at(t, tk - 0.25, 0.6)) * a
    if c1 > 0:                                               # every grid inside, one sparseness after another
        s2 = at(t, te - 0.3, 0.8)
        fs = [g for m in (2, 3, 4, 5, 6) for g in normal_forms(m)]
        i = int((t - B.s(6)) / 0.30) % len(fs)
        patch(ax, lerp(8, 4.7, s2), 6.15, 5.2, 3.3, 0.40, [(lambda x_, y_: member(fs[i], x_, y_), GOLD, 1.6, 1.0)], a=c1, base=0.8)
        th = 0.25 * t
        Q = d['rose'] @ np.array([[math.cos(th), math.sin(th)], [-math.sin(th), math.cos(th)]])
        ax.scatter(11.4 + 1.85 * Q[:, 0], 6.15 + 1.85 * Q[:, 1], s=20, color=GOLD, alpha=c1 * s2, linewidths=0, zorder=4)
        lab(ax, 11.4, 4.02, r'in powers of $p^3$', c1 * at(t, cue(B, 6, 'the shells') + 0.2, 0.5), GREY, 22)
        lab(ax, 6.6, 3.95, 'every dial at the far end', c1 * at(t, cue(B, 6, 'every dial') - 0.1, 0.5), GOLD, 24)
    c2 = at(t, tk - 0.1, 0.6) * (1 - at(t, tn - 0.25, 0.6)) * a
    if c2 > 0:
        f = at(t, tk - 0.1, 1.8)
        x = np.linspace(-1.1071598, 0.2695, 260)
        z = np.sqrt(np.clip(x ** 3 - x + 0.25, 0, None))
        x_ = np.linspace(0.8375654, 2.05, 200)
        z_ = np.sqrt(np.clip(x_ ** 3 - x_ + 0.25, 0, None))
        for u_, v_ in ((np.concatenate([x, x[::-1]]), np.concatenate([z, -z[::-1]])), (np.concatenate([x_[::-1], x_]), np.concatenate([z_[::-1], -z_]))):
            px, py = partial(7.2 + 2.0 * u_, 6.15 + 0.72 * v_, f)
            glow(ax, px, py, GOLD, c2, lw=3.6)
        for m, (u_, v_) in enumerate(((0, 0), (1, 0), (-1, -1), (2, -3), (0.25, -0.625), (0, -1), (1, -1), (-1, 0), (2, 2), (0.25, -0.375))):
            glowdot(ax, 7.2 + 2.0 * u_, 6.15 + 0.72 * (v_ + 0.5), WHITE, c2 * at(t, tk + 0.9 + 0.08 * m, 0.4), ms=9, r=2)
        lab(ax, 8, 3.92, 'inside the edge, at every good prime', c2 * at(t, cue(B, 6, 'all inside') + 0.1, 0.5), GREEN, 24)
    c3 = at(t, tn - 0.1, 0.7) * a
    if c3 > 0:
        amp = math.cos(3.2 * (t - tn))
        g = d['wave'] * amp
        im = wave_cmap()(np.clip(0.5 + 0.5 * np.sign(g) * np.abs(g) ** 0.75, 0, 1))
        im[..., 3] = c3
        ax.imshow(im, extent=(3.6, 12.4, 4.45, 8.35), origin='lower', interpolation='bilinear', zorder=2, aspect='auto')
        ax.set_xlim(0, 16)
        ax.set_ylim(0, 9)
        lab(ax, 8, 4.05, 'never at the far end: proved', c3 * at(t, cue(B, 6, 'never at') - 0.1, 0.5), GREEN, 24)
        lab(ax, 8, 3.50, 'inside at every prime computed; always: open', c3 * at(t, cue(B, 6, 'inside too') + 0.2, 0.5), RED, 24)


@lru_cache(maxsize=1)
def wave_cmap():
    from matplotlib.colors import LinearSegmentedColormap
    return LinearSegmentedColormap.from_list('wave', [(0, '#7fd8ee'), (0.28, '#2b7fa6'), (0.5, '#0f1420'), (0.72, '#a87424'), (1, '#ffd27a')])


# ------------------------------------------------------------------------------------------------------------ data once

GROUPS = [(0, 1), (1, 2), (2, 4), (4, 8), (8, 16)]           # primes by their number of digits


def prime_sums():
    """For s in a table: the sum of p^(-s) over the primes with 1, 2, 3-4, 5-8, 9-16 digits. Up to ten million every prime; beyond, the exact
    number of primes between neighbouring marks 10^(j/10), spread inside a mark as 1/log x."""
    from sage.all import prime_pi, floor
    S = np.concatenate([np.linspace(0.34, 1.6, 505), np.linspace(1.61, 4.8, 160)])
    pr = primes_upto(10 ** 7)
    lp = np.log(pr.astype(float))
    G = np.zeros((5, len(S)))
    for j, (a, b) in enumerate(GROUPS):
        l = lp[(pr > 10 ** a) & (pr < 10 ** min(b, 7))] if a else lp[pr < 10]
        for i0 in range(0, len(l), 20000):
            G[j] += np.exp(-np.outer(S, l[i0:i0 + 20000])).sum(1)
    marks = np.arange(70, 161)
    pi = np.array([int(prime_pi(int(floor(10 ** (m // 10) * 10.0 ** ((m % 10) / 10))))) for m in marks], float)
    for m, n0, n1 in zip(marks[:-1], pi[:-1], pi[1:]):
        u = np.linspace(m / 10, (m + 1) / 10, 33) * math.log(10)                            # log x
        w = np.exp(u) / u
        w[1:-1:2] *= 4
        w[2:-1:2] *= 2                                       # Simpson
        G[3 if m < 80 else 4] += (n1 - n0) * (np.exp(-np.outer(S, u)) @ w) / w.sum()
    return S, G


def even_sums(N=10 ** 6, M=60000):
    """The three examples of the last beat. Prime powers weighed by log p, less their share, in units of the square root: the primes of the square
    grid (the number p^k counts once for each of its ideals of that size), and the primes that leave one, or three, on division by four. And the
    misses of y^2 + y = x^3 - x, each weighed by log p and added up, over x; beside it the same sum with every miss taken the same way."""
    L = np.zeros(N + 1)
    for p in primes_upto(N):
        q = int(p)
        while q <= N:
            L[q] = math.log(p)
            q *= int(p)
    n = np.arange(N + 1)
    x = np.unique(np.round(np.geomspace(20, N, 1400)).astype(int))
    err = lambda w, c: (np.cumsum(L * w)[x] - c * x) / np.sqrt(x)
    ps = primes_upto(M)
    miss = np.array([trace37(int(p)) for p in ps])
    net, one_way = np.cumsum(miss * np.log(ps)) / ps, np.cumsum(np.abs(miss) * np.log(ps)) / ps
    u = np.log(x / x[0]) / math.log(x[-1] / x[0])
    k = ps >= 20
    v = np.log(ps[k] / 20) / math.log(M / 20)
    print('p3_euler, even: grid', *np.round([err(1 + np.array([0, 1, 0, -1])[n % 4], 1).min(), err(1 + np.array([0, 1, 0, -1])[n % 4], 1).max()], 2), 'classes',
          *[np.round(np.abs(err(n % 4 == a, 0.5)).max(), 2) for a in (1, 3)], 'misses, net', np.round([net[k].min(), net[k].max()], 2), 'one way', round(one_way[-1], 1), flush=True)
    return dict(u=u, grid=err(1 + np.array([0, 1, 0, -1])[n % 4], 1.0), one=err(n % 4 == 1, 0.5), three=err(n % 4 == 3, 0.5), v=v, net=net[k], way=one_way[k])


def prepare(work):
    g = data_path(work, 'p3_euler_lines.npz')
    if not os.path.exists(g):
        from sage.all import pari, EllipticCurve
        top = 56
        read = lambda L: np.array([float(z) for z in pari.lfunzeros(L, top)])
        zeta, chi, curve = read(1), read(-4), read(pari(EllipticCurve([0, 0, 1, -1, 0])))
        print('p3_euler, lines: first zeros of zeta', zeta[:2], 'of the character by four', chi[:2], 'of the curve', curve[:3], flush=True)
        np.savez(g, two=np.sort(np.concatenate([zeta, chi])), curve=curve)
    g = data_path(work, 'p3_euler_even.npz')
    if not os.path.exists(g):
        np.savez(g, **even_sums())
    f = data_path(work, 'p3_euler.npz')
    check_grids()
    if os.path.exists(f):
        return
    import mpmath
    import importlib
    bil = importlib.import_module('sec.p3_billiard')
    bil.prepare(work)
    d = np.load(data_path(work, 'p3_billiard.npz'))
    S, G = prime_sums()
    h = np.geomspace(1e-5, 3.8, 260)
    P = np.array([float(mpmath.primezeta(1 + float(x))) for x in h])
    zeros = np.array([float(mpmath.zetazero(k).imag) for k in range(1, 13)])
    V = np.array([v for v in itertools.product((-1.0, 0.0, 1.0), repeat=8) if sum(map(abs, v)) == 2]
                 + [v for v in itertools.product((-0.5, 0.5), repeat=8) if sum(x < 0 for x in v) % 2 == 0])
    assert V.shape == (240, 8)
    pos = V[V @ np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9]) > 0]             # E8 in its Coxeter plane, as in p3_ladder
    sums = {tuple(np.round(p + q, 3)) for p in pos for q in pos}
    C = np.eye(8)
    for r in [v for v in pos if tuple(np.round(v, 3)) not in sums]:
        C = C @ (np.eye(8) - np.outer(r, r))
    w, U = np.linalg.eig(C)
    z = U[:, int(np.argmin(np.abs(np.angle(w) - 2 * math.pi / 30)))]
    e1 = np.real(z) / np.linalg.norm(np.real(z))
    e2 = np.imag(z) - (np.imag(z) @ e1) * e1
    rose = np.column_stack([V @ e1, V @ (e2 / np.linalg.norm(e2))])
    rose /= np.hypot(*rose.T).max()
    keep = np.abs(d['xs']) < 2.9
    top = d['ys'] < 2.6
    one = int(np.argmin(np.abs(S - 1)))
    print('p3_euler: steps at one', np.round(G[:, one], 4), 'sum to 10^16', G[:, one].sum(), 'Mertens', math.log(16 * math.log(10)) + 0.2614972,
          '| P(1.5)', np.interp(0.5, h, P), G[:, int(np.argmin(np.abs(S - 1.5)))].sum(), flush=True)
    np.savez(f, S=S, G=G, h=h, P=P, zeros=zeros, rose=rose, wave=d['wave'][top][:, keep][::2, ::2], cn=d['cn'])


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p3_euler.npz')))


@lru_cache(maxsize=1)
def EVEN():
    return dict(np.load(data_path(workdir(), 'p3_euler_even.npz')), **np.load(data_path(workdir(), 'p3_euler_lines.npz')))


def steps(s):
    """The five steps of the sum of p^(-s), and its limit (None from s = 1 down)."""
    d = D()
    g = np.array([math.exp(np.interp(s, d['S'], np.log(q))) for q in d['G']])
    return g, (float(np.interp(math.log(s - 1), np.log(d['h']), d['P'])) if s > 1 + 1e-5 else None)


# ------------------------------------------------------------------------------------------------------- where it breaks

@lru_cache(maxsize=1)
def lines(cols=33, rows=40):
    """The first primes in reading order: (column, row, prime)."""
    return np.array([(k % cols, k // cols, p) for k, p in enumerate(primes_upto(12000)[:cols * rows])], float)


def endless(ax, a, z):
    """One side for each prime for zeta at 1.3, 1/(1 - p^(-1.3)) long: the bright end is what it has beyond one. z: the zoom."""
    T = lines()
    w, h, u = 2.45 * z, 1.12 * z, 1.22 * z
    x, y = 0.95 + w * T[:, 0], 8.0 - h * (T[:, 1] + 0.5)
    k = (x < 16) & (y > 0.5)
    x, y, p = x[k], y[k], T[k, 2]
    L = u / (1 - p ** -1.3)
    e = 0.17 * h

    def bars(k, x0, x1, c):
        ax.add_collection(PolyCollection(np.stack([np.stack([x0, y - e], -1), np.stack([x1, y - e], -1), np.stack([x1, y + e], -1), np.stack([x0, y + e], -1)], 1)[k],
                                         facecolors=c, edgecolors='none', alpha=a, zorder=3))
    bars(L > 0, x, x + u, mix(BG, BLUE, 0.55))
    bars(L - u > 0.012, x + u, x + L, WHITE)
    f = min(1.0, max(0.0, (z - 0.80) / 0.2))                 # the numbers go when they are too small to read
    if f > 0:
        for i in range(len(x)):
            lab(ax, x[i] + 0.5 * u, y[i] + 0.42 * h, str(int(p[i])), a * f, GREY, 21 * min(1, z), z=5)
            lab(ax, x[i] + 0.5 * (L[i] + w), y[i], r'$\times$', a * f, WHITE, 22 * min(1, z), z=5)


def scene_row(ax, t, B):
    """Beat 7: the grids inside a row, one for each whole number; one column for each prime; the columns peeled into layers."""
    if t < B.s(7) - 0.2 or t > B.s(8) + 1.0:
        return
    tr, tz, tn = cue(B, 7, 'Take a single'), cue(B, 7, "that's Riemann"), cue(B, 7, 'No one')
    tm, tp = cue(B, 7, 'there are just'), cue(B, 7, 'So peel')
    a = at(t, tr - 0.7, 0.7) * (1 - at(t, tn - 0.5, 0.6))
    if a > 0:
        ks = np.arange(0, 25)
        for n in range(1, 11):
            q = at(t, (tr - 0.7) if n == 1 else cue(B, 7, 'with one') + 0.17 * (n - 2), 0.45)
            if q <= 0:
                continue
            up1 = at(t, cue(B, 7, 'with one') - 0.5, 0.8)
            y = lerp(4.5, 7.75, up1) - 0.68 * (n - 1) * q
            on = ks % n == 0
            g = (t - cue(B, 7, 'Add them')) / 0.16 - (n - 1)
            hit = math.exp(-((g % 14.0) - 0.8) ** 2 / 1.2) if g > 0 else 0.0
            X = 2.6 + 0.5 * ks
            ax.plot(X[~on], np.full((~on).sum(), y), 'o', ms=3.5, color=GREY, alpha=0.45 * a * q, mec='none', zorder=2)
            ax.plot(X[on], np.full(on.sum(), y), 'o', ms=11 + 6 * hit, color=WHITE if n == 1 else mix(GOLD, WHITE, 0.7 * hit), alpha=a * q, mec='none', zorder=3)
            lab(ax, 1.75, y, str(n), a * q ** 4 * up1, GREY, 22)
        q = at(t, tz - 0.1, 0.6) * a
        if q > 0:
            ax.add_patch(mp.FancyBboxPatch((4.3, 3.75), 7.4, 1.5, boxstyle='round,pad=0,rounding_size=0.2', fc=BG, ec=YELLOW, lw=2, alpha=0.94 * q, zorder=6))
            lab(ax, 8, 4.5, r'$\zeta(s)=1+\frac{1}{2^s}+\frac{1}{3^s}+\frac{1}{4^s}+\cdots$', q, WHITE, 34)
    b = at(t, tn - 0.3, 0.6) * (1 - at(t, tp - 0.1, 0.6))
    if b > 0:                                                # the product: one side for each prime, near and then far
        endless(ax, b, math.exp(keyed(t, [(tn + 1.0, math.log(1.7)), (tp + 0.4, math.log(0.19))])))
        lab(ax, 0.95, 8.45, 'in a row: one root for each prime', b, GREY, 22, ha='left')
    # one column for each prime, in logarithms
    b = at(t, tp, 0.6) * (1 - at(t, B.s(8) - 0.35, 0.5))
    if b <= 0:
        return
    s = 1.3
    ps = primes_upto(100)[:10].astype(float)
    dx = 1.42
    up = 7.2
    peel = [0.0, at(t, cue(B, 7, 'twice') - 0.5, 0.9), at(t, cue(B, 7, 'three times') - 0.5, 0.9)]
    base = [1.55, 5.05, 7.05]
    n = len(ps)
    x = 1.0 + dx * np.arange(n)
    for k in range(n):
        q = b * at(t, tp + 0.05 * k, 0.5)
        p = int(ps[k])
        lab(ax, x[k] + 0.36 * dx, 1.2, str(p), q, WHITE, 22)
        lab(ax, x[k] + 0.36 * dx, base[1] - 0.32, str(p * p), q * peel[1], LAY[1], 22)
        lab(ax, x[k] + 0.36 * dx, base[2] - 0.32, str(p ** 3), q * peel[2], LAY[2], 20)
    y = np.full(n, base[0])
    ap = np.array([at(t, tp - 0.1 + 0.05 * k, 0.6) for k in range(n)])
    for k in range(1, 7):
        h = up * ps[:n] ** (-k * s) / k * ap
        j = min(k, 3) - 1
        y1 = y + (base[j] - base[0] - (up * ps[:n] ** -s if k > 1 else 0) - (up * ps[:n] ** (-2 * s) / 2 if k > 2 else 0)) * peel[j]
        ax.add_collection(PolyCollection(np.stack([np.stack([x, y1], -1), np.stack([x + 0.72 * dx, y1], -1), np.stack([x + 0.72 * dx, y1 + h], -1), np.stack([x, y1 + h], -1)], 1),
                                         facecolors=mix(BG, LAY[j], 0.92 if k < 4 else 0.6), edgecolors='none', alpha=b, zorder=3))
        y = y + h
    ax.plot([0.8, 15.4], [base[0]] * 2, color=GREY, lw=1.6, alpha=b, zorder=4)
    lab(ax, 15.3, 3.6, 'one column for each prime\n(in logarithms, so a product adds up)', b * (1 - peel[1]), GREY, 22, ha='right')
    for j, s_ in enumerate(('once', 'twice', 'three times')):
        q = b * at(t, cue(B, 7, s_) - 0.2, 0.5)
        if j:
            ax.plot([0.8, 15.4], [base[j]] * 2, color=GREY, lw=1.2, alpha=0.7 * b * peel[j], zorder=4)
        lab(ax, 15.3, base[j] + (1.6, 0.75, 0.55)[j], s_, q, LAY[j], 30, ha='right')


SX = lambda s: 1.0 + 9.6 * s                                 # the slider: 0 at the left, 1.5 at the right


def sigma_at(t, B):
    t1, t2, t3 = cue(B, 8, 'At one'), cue(B, 8, 'The second'), cue(B, 8, 'it gives out')
    return keyed(t, [(B.s(8) + 0.4, 1.46), (t1 + 0.3, 1.0), (t2 - 0.3, 1.0), (t3 + 0.1, 0.5), (B.s(9) + 9, 0.5)])


def stair(ax, x0, y0, w, unit, g, col, a, top, z=3, n=5, ghost=False):
    """The steps g, each standing on the last, cut off at `top`."""
    s = 0.0
    dx = w / n
    for j, h in enumerate(g):
        y1, y2 = y0 + unit * s, min(top, y0 + unit * (s + h))
        s += h
        if j * dx > w - 1e-6:
            break
        if y1 >= top:
            if not ghost:
                ax.add_patch(mp.Rectangle((x0 + j * dx, y0), 0.96 * dx, top - y0, fc=col, ec='none', alpha=0.16 * a, zorder=z - 0.1))
            continue
        if ghost:
            ax.plot([x0 + j * dx, x0 + (j + 0.96) * dx, x0 + (j + 0.96) * dx, x0 + j * dx, x0 + j * dx], [y1, y1, y2, y2, y1], color=WHITE, lw=2.4, ls=(0, (3, 2)), alpha=a, zorder=z)
        else:
            wd = min(0.96 * dx, w - j * dx)
            ax.add_patch(mp.Rectangle((x0 + j * dx, y1), wd, y2 - y1, fc=col, ec='none', alpha=a, zorder=z))
            ax.add_patch(mp.Rectangle((x0 + j * dx, y0), wd, y1 - y0, fc=col, ec='none', alpha=0.16 * a, zorder=z - 0.1))


PX = (0.95, 6.05, 11.15)                                     # the left edges of the three panels


def scene_layers(ax, t, B):
    """Beat 8: the running sum of each layer, one step for each doubling of the digits, as the exponent goes down."""
    a = at(t, B.s(8) + 0.05, 0.6) * (1 - at(t, B.s(9) - 0.1, 0.7))
    if a <= 0:
        return
    s = sigma_at(t, B)
    t1, t2, t3 = cue(B, 8, 'At one'), cue(B, 8, 'The second'), cue(B, 8, 'it gives out')
    y0, top, w, unit = 2.75, 7.45, 3.9, 1.16
    names = ('every prime once', 'every prime twice', 'three times')
    for k in range(3):
        g, lim = steps((k + 1) * s)
        dead = at(1.02 - (k + 1) * s, 0.0, 0.02)
        col = mix(LAY[k], RED, dead)
        zoom = 0.0
        if k == 0:                                           # at one: more and more steps, all alike
            zoom = 1.25 * max(0.0, t - t1 - 0.7) * (1 - at(t, t2 - 0.4, 0.5))
        if k == 1:                                           # and at one half the second does the same
            zoom = 1.6 * max(0.0, t - t3 - 0.9)
        n = 5 + zoom
        if zoom > 0:
            g = np.concatenate([g, np.full(int(zoom) + 2, math.log(2))])
        stair(ax, PX[k], y0, w, unit * 5 / n, g, col, a, top, n=n)
        ax.plot([PX[k] - 0.1, PX[k] + w + 0.1], [y0, y0], color=GREY, lw=1.8, alpha=a, zorder=4)
        lab(ax, PX[k] + w / 2, 8.1, names[k], a, col, 27)
        if lim is not None and y0 + unit * lim < top + 0.4:
            f = a * (1 - at(y0 + unit * lim, top, 0.4))
            ax.plot([PX[k] - 0.1, PX[k] + w + 0.1], [y0 + unit * lim] * 2, color=GREEN, lw=2.4, ls=(0, (5, 4)), alpha=f, zorder=5)
            if k == 0:
                lab(ax, PX[k] + 0.0, y0 + unit * lim + 0.3, 'never gets past this', f * at(t, B.s(8) + 0.7, 0.6), GREEN, 22, ha='left')
        elif dead > 0.3 or k == 0 and lim is None:
            arrow(ax, PX[k] + w + 0.28, y0 + 0.4, PX[k] + w + 0.28, top, a * dead, RED, lw=3.4, head=24)
    lab(ax, PX[0] + w / 2, y0 - 0.34, 'each step: twice the digits', a * (1 - at(t, t2, 0.5)), GREY, 22)
    # the first layer's stairs at one, carried over to the second
    q = at(t, t2 + 0.2, 0.5) * (1 - at(t, t3 + 0.6, 0.4)) * a
    if q > 0:
        g, _ = steps(1.0)
        stair(ax, lerp(PX[0], PX[1], at(t, t2 + 0.6, 1.6)), y0, w, unit, g, WHITE, q * 0.9, top, z=6, ghost=True)
    slider(ax, t, B, s, a * (1 - at(t, B.s(9) - 0.25, 0.3)))


def slider(ax, t, B, s, a):
    y = 1.35
    ax.plot([SX(0.0), SX(1.5)], [y, y], color=GREY, lw=4, alpha=a, zorder=3, solid_capstyle='round')
    for v, tx, k in ((1.0, '1', 0), (0.5, r'$\frac{1}{2}$', 1), (0.0, '0', 9)):
        hit = at(v - s, -0.012, 0.012) if k < 2 else 0.0
        c = mix(WHITE, YELLOW if v == 0.5 else RED, hit)
        ax.plot([SX(v)] * 2, [y - 0.17, y + 0.17], color=c, lw=4, alpha=a, zorder=4)
        lab(ax, SX(v) + 0.32, y - 0.38, tx, a, c, 34 if v == 0.5 else 26)
    lab(ax, SX(1.25), y - 0.42, 'exponent', a, GREY, 22)
    glowdot(ax, SX(s), y, WHITE, a, ms=18, zorder=6)


# ------------------------------------------------------------------------------------------------------ the seam and the end

def scene_seam(ax, t, B):
    """Beat 9: both layers' sums as walls: the first at one, the second at one half, and the second's mirror image. Then the flip, and the beam."""
    a = at(t, B.s(9) - 0.2, 0.8)
    tb = cue(B, 9, 'What settles')
    keep = t < tb - 0.1                                      # from there on the line belongs to the last picture
    a *= 1 - at(t, tb - 0.2, 0.8)
    if a <= 0:
        return
    d = D()
    u = at(t, B.s(9) - 0.1, 1.2)                             # the slider's line grows into the strip
    X = lambda s: lerp(SX(s), 8 + 8.0 * (s - 0.5), u)
    y0 = lerp(1.35, 1.55, u)
    top = 8.25
    ts, tr, tp, tf = cue(B, 9, 'and one half'), cue(B, 9, 'Right of'), cue(B, 9, 'The product'), cue(B, 9, 'The flip gets')
    ax.plot([X(-0.45), X(1.45)], [y0, y0], color=GREY, lw=3, alpha=a, zorder=4)
    for v, tx in ((0.0, '0'), (0.5, r'$\frac{1}{2}$'), (1.0, '1')):
        lab(ax, X(v) + 0.32 * (1 - u), y0 - lerp(0.38, 0.45, u), tx, a, YELLOW if v == 0.5 else WHITE, 34 if v == 0.5 else 26)
    lab(ax, 15.4, y0 - 0.42, 'exponent', a, GREY, 22, ha='right')
    walls = 1 - at(t, tf + 0.3, 1.0)
    unit = 1.05
    h = d['h']
    y1 = y0 + unit * d['P']
    draw1 = at(t, B.s(9) - 0.1, 1.2)
    mir = at(t, cue(B, 9, 'the flip') - 0.3, 1.1)

    def wall(xs, ys, col, al, fill=0.15):
        k = ys < top
        xs, ys = np.append(xs[k], xs[k][-1]), np.append(ys[k], ys[k][-1])
        ax.fill_between(xs, y0, ys, color=col, alpha=fill * al, lw=0, zorder=2)
        glow(ax, xs[:-1], ys[:-1], col, al, lw=3.2, r=2, zorder=4)
    o = np.argsort(-h)
    wall(X(0.5 + h[o] / 2), y1[o], GOLD, a * draw1 * walls)                                  # the second layer: the sum of p^(-2s)
    if mir > 0:
        c = math.cos(math.pi * mir)                          # the mirror image swings over
        xs = X(0.5 + h[o] / 2)
        wall(X(0.5) + (xs - X(0.5)) * (c if mir < 1 else -1.0), y1[o], mix(GOLD, PURPLE, mir), a * walls * at(mir, 0.02, 0.1))
        flip_arrow(ax, (X(0.86), 5.3), (X(0.14), 5.3), a * mir * walls * (1 - at(t, tr - 0.2, 0.5)), rad=0.42)
    sm = at(t, ts, 0.7)
    glow(ax, [X(0.5)] * 2, [y0, top], YELLOW, a * sm * keep, lw=3 + 5 * math.exp(-((t - ts - 0.8) / 0.4) ** 2), r=3, zorder=5)
    lab(ax, X(0.5) - 0.25, 8.0, 'the seam', a * sm * walls, YELLOW, 26, ha='right')
    # only the first layer in trouble
    q1 = at(t, tr - 0.1, 0.7) * walls
    if q1 > 0:
        wall(X(1 + h[o]), y1[o], BLUE, a * q1, fill=0.10)
        ax.add_patch(mp.Rectangle((X(0.5), y0), X(1) - X(0.5), top - y0, fc=BLUE, ec='none', alpha=0.13 * a * q1, zorder=1))
        lab(ax, (X(0.5) + X(1)) / 2, 7.55, 'only the first layer\nis in trouble', a * q1 * (1 - at(t, tf - 0.2, 0.4)), BLUE, 23)
    q2 = at(t, tp, 0.7) * a
    if q2 > 0:                                               # where the product holds
        ax.add_patch(mp.Rectangle((X(1), y0), X(1.45) - X(1), top - y0, fc=GREEN, ec='none', alpha=0.20 * q2, zorder=1))
        ax.plot([X(1)] * 2, [y0, top], color=GREEN, lw=4, alpha=q2, zorder=5)
        lab(ax, (X(1) + X(1.45)) / 2, 7.35, 'the product\nholds', q2, GREEN, 24)
    q3 = at(t, tf - 0.1, 0.9) * a
    if q3 > 0:                                               # what is known only through the flip, in another colour
        x1 = lerp(X(1), X(0), at(t, tf + 0.3, 1.0))
        ax.add_patch(mp.Rectangle((x1, y0), X(1) - x1, top - y0, fc=PURPLE, ec='none', alpha=0.10 * q3, zorder=1))
        ax.add_patch(mp.Rectangle((X(-0.45), y0), X(0) - X(-0.45), top - y0, fc=PURPLE, ec='none', alpha=0.24 * q3 * at(t, tf + 0.4, 0.8), zorder=1))
        lab(ax, (X(-0.45) + X(0)) / 2, 7.35, 'only through\nthe flip', q3 * at(t, tf + 0.5, 0.6), mix(PURPLE, WHITE, 0.35), 24)
        flip_arrow(ax, (X(1.2), 5.9), (X(-0.2), 5.9), q3, rad=0.30, lw=4, head=30)
    # a zero that might be hiding there; the flip gives it a twin, and says no more
    zq = at(t, cue(B, 9, 'could hide') - 0.1, 0.5) * a
    if zq > 0:
        ph, calm = 1.5 * (t - tr), 1 - at(t, tf - 0.4, 0.8)
        x, y = X(0.76) + 1.0 * calm * math.sin(0.9 * ph), 4.3 + 0.75 * calm * math.sin(1.43 * ph)
        tw = at(t, cue(B, 9, 'has a twin') - 0.35, 0.8)
        for x_, q in ((x, zq), (lerp(x, 16 - x, tw), zq * tw)):
            ax.add_patch(mp.Circle((x_, y), 0.26, fill=False, ec=RED, lw=4, ls=(0, (2, 1.4)), alpha=q, zorder=6))
            lab(ax, x_, y, '?', q, RED, 24)
        if tw > 0:
            ax.plot([x - 0.4, lerp(x, 16 - x, tw) + 0.4], [y, y], color=RED, lw=2, ls=(0, (3, 3)), alpha=0.7 * zq * tw, zorder=5.5)


TRAY = 4.72                                                  # how far out the two trays of the last beam hang


def scene_beam(ax, t, B, rest=1.0, line=1.0):
    """Beat 9's end (schematic): the balance of p2_balance, every prime on one arm and the ordinary size on the other, under the line of the zeros.
    A pair of zeros leaves the line, a surplus of primes comes down on their arm, infinity cannot pay, and the pair has to go back. In beat 10 the
    beam goes, and the line with its zeros stays. `rest` and `line` fade the picture and its yellow line: p3_one opens on this picture and takes the
    line away with it."""
    tb, tz = cue(B, 9, 'What settles'), cue(B, 9, 'a zero off')
    a = at(t, tb - 0.1, 0.8) * rest
    if a <= 0:
        return
    a *= 1 - at(t, B.s(10) + 0.1, 0.8)
    end = B.e(9) - 0.45 - BEATS[9][1]                        # the last word
    go = at(t, tb - 0.1, 0.9)
    y0, top = lerp(1.55, 3.55, go), 8.25
    X = lambda v: 8 + 8.0 * (v - 0.5)
    for v, tx in ((0.0, '0'), (0.5, r'$\frac{1}{2}$'), (1.0, '1')):
        if v != 0.5:
            ax.plot([X(v)] * 2, [y0, top], color=DIM, lw=2, alpha=a, zorder=2)
        lab(ax, X(v) + (0.35 if v == 0.5 else 0), y0 - 0.42, tx, a, YELLOW if v == 0.5 else WHITE, 32 if v == 0.5 else 26)
    ax.plot([X(0), X(1)], [y0, y0], color=GREY, lw=2.4, alpha=a, zorder=3)
    glow(ax, [8, 8], [y0, top], YELLOW, line, lw=3.4, r=3, zorder=5)
    # the zeros; two neighbours can meet, and part
    out, back = at(t, tz + 0.1, 1.5), at(t, end + 0.35, 0.9)
    off = out * (1 - back)
    zs = [g for g in D()['zeros'] if g < 54]
    m = 6
    mid = (zs[m] + zs[m + 1]) / 2
    for k, g in enumerate(zs):
        q = at(t, tb + 0.08 * k, 0.4) * rest
        x = 8.0
        if k in (m, m + 1) and off > 0:
            sg = 1 if k == m else -1
            g = lerp(g, mid, min(1, off / 0.35))
            x = 8 + sg * 1.9 * ease((off - 0.35) / 0.65)
        c = mix(GOLD, RED, min(1, off / 0.35)) if k in (m, m + 1) else GOLD
        glowdot(ax, x, y0 + 0.083 * g, c, q, ms=15 if c != GOLD else 11, zorder=7)
    # the beam: primes on the left arm, infinity on the right
    w = at(t, tz + 0.9, 1.0) * (1 - at(t, end + 0.75, 0.8))
    th = 0.075 * w + 0.012 * math.sin(3.0 * (t - tb)) * math.exp(-1.2 * max(0, t - tb))
    c, s, yb = math.cos(th), math.sin(th), 1.35
    ax.add_patch(mp.Polygon([(7.55, 0.6), (8.45, 0.6), (8, yb)], closed=True, color=GREY, alpha=a, lw=0, zorder=2))
    L, R = (8 - TRAY * c, yb - TRAY * s), (8 + TRAY * c, yb + TRAY * s)
    ax.plot([L[0], R[0]], [L[1], R[1]], color=mix(WHITE, RED, w), lw=4.5, alpha=a, solid_capstyle='round', zorder=3)
    for (x, y), wd, name in ((L, 5.3, 'size at each prime'), (R, 4.2, 'ordinary size')):
        ax.plot([x, x], [y, y + 0.45], color=mix(WHITE, RED, w), lw=4, alpha=a, zorder=2.9)
        ax.add_patch(mp.FancyBboxPatch((x - wd / 2 + 0.1, y + 0.45), wd - 0.2, 0.52, boxstyle='round,pad=0.1,rounding_size=0.12', fc='#1a2030', ec=mix(WHITE, RED, w), lw=2.4,
                                       alpha=a, zorder=3.2))
    lab(ax, L[0] - 0.2, L[1] + 0.02, 'size at primes', a, GREY, 22, ha='right')
    lab(ax, R[0] + 0.2, R[1] + 0.02, 'ordinary size', a, GREY, 22, ha='left')
    for k, p in enumerate(('2', '3', '5', '7', '11', '13', r'$\cdots$')):
        lab(ax, L[0] - 2.16 + 0.72 * k, L[1] + 0.71, p, a, WHITE, 25)
    lab(ax, R[0], R[1] + 0.71, r'$\infty$', a, WHITE, 36)
    for k, dx in enumerate((-2.2, -1.6, -0.95, -0.25, 0.4)):    # the surplus a stray pair would bring
        u = at(t, tz + 0.45 + 0.13 * k, 0.6) * (1 - at(t, end + 0.5 + 0.06 * k, 0.5))
        if u > 0:
            rad = 0.21 + 0.02 * (k % 3)
            glowdot(ax, L[0] + dx, L[1] + 1.04 + rad + 0.55 * (1 - u), RED, a * u, ms=22 + 3 * (k % 3), r=1, zorder=6)
    lab(ax, 0.75, 3.35, 'too many primes', a * w, RED, 24, ha='left')
    lab(ax, 15.4, 8.35, 'schematic', 0.85 * a, GREY, 20, ha='right')


WINDOWS = ((3.75, 6.05, 5.7), (12.25, 6.05, 5.7), (8.0, 1.98, 8.6))      # beat 10: the middle and the width of each example
UNIT = 0.72                                                  # one square root on the screen; the misses' unit, x, is 0.27


LINES = ((7.10, 4.60, 7.50), (8.90, 4.60, 7.50), (3.35, 1.17, 2.79))      # where the line of each example stands: x, foot and top


def scene_even(ax, t, B):
    """Beat 10: the line has fellows, one for a number system, one for sorting by remainder, one for a curve (their zeros computed). With all of them settled,
    three examples: two families of primes in their corridors, and the misses of one curve, which nearly cancel, where all of them the same way would have
    run off the page."""
    if t < B.s(10) - 0.1:
        return
    out = 1 - at(t, B.e(10) - 0.75, 0.7)
    if out <= 0:
        return
    d = EVEN()
    own = [cue(B, 10, f) for f in ('Every number', 'and so does', 'and every curve')]
    say = [cue(B, 10, f) for f in ('in every number', 'in every remainder', 'And the misses')]
    c_set = cue(B, 10, 'With the lines')

    def pulse(x, y0, y1, lw):                                # a light runs up a line as they are called settled
        u = 5.0 * (t - c_set) / 1.5 - 0.5
        if -0.5 < u < 5.5:
            y = np.linspace(y0, y1, 40)
            c = np.exp(-((np.linspace(0, 4.0, 40) - u) / 0.5) ** 2) * out
            ax.add_collection(LineCollection([[(x, p), (x, q)] for p, q in zip(y, y[1:])], colors=[(1, 1, 1, float(v)) for v in c[1:]], linewidths=lw, zorder=6))
    pulse(8, 3.55, 8.25, 9)
    for i, (cx, cy, w) in enumerate(WINDOWS):
        g = at(t, own[i] - 0.1, 1.1)                         # its line comes out of the middle one
        if g <= 0:
            continue
        X, y0, y1 = LINES[i]
        X, y0, y1 = lerp(8, X, g), lerp(3.55, y0, g), lerp(8.25, y1, g)
        on = min(1.0, 3 * g) * out
        glow(ax, [X, X], [y0, y1], YELLOW, on, lw=3.0, r=2, zorder=5)
        for z in (d['two'], d['two'], d['curve'])[i]:
            y = y0 + lerp(0.083, 0.052, g) * z
            if y < y1 - 0.03:
                glowdot(ax, X, y, GOLD, on * at(g, 0.4, 0.5), ms=7, r=1, zorder=5.5)
        pulse(X, y0, y1, 6)
        a = at(t, own[i] + 0.7, 0.7) * out
        if a <= 0:
            continue
        x0, x1 = cx - w / 2, cx + w / 2
        # middle of the corridor, half its height, the curve in units of the screen, its colour. The walls: two square roots, one, and three times x.
        # The misses are drawn as in p1_bsd: up is over, more points than one an hour
        curves = (((cy, 2 * UNIT, d['u'], UNIT * d['grid'], BLUE),), ((cy + 0.76, UNIT, d['u'], UNIT * d['one'], TEAL), (cy - 0.76, UNIT, d['u'], UNIT * d['three'], PINK)),
                  ((cy, 0.81, d['v'], -0.27 * d['net'], GOLD),))[i]
        run = min(1.0, max(0.0, (t - (cue(B, 10, 'the primes are') if i == 0 else say[i]) + 0.2) / (4.8, 3.2, 2.4)[i]))                # the count goes on to larger and larger numbers
        for m_, h, u, y, c in curves:
            ax.add_patch(mp.Rectangle((x0, m_ - h), w, 2 * h, fc=YELLOW, ec='none', alpha=0.07 * a, zorder=1))
            for sg in (-1, 1):
                ax.plot([x0, x1], [m_ + sg * h] * 2, color=YELLOW, lw=2.4, alpha=0.75 * a, zorder=3)
            ax.plot([x0, x1], [m_, m_], color=DIM, lw=1.2, alpha=0.8 * a, zorder=2)
            k = int(np.searchsorted(u, run))
            if k > 1:
                ax.plot(x0 + w * u[:k], m_ + y[:k], color=c, lw=2.0, alpha=a, zorder=5, solid_joinstyle='round')
                glowdot(ax, x0 + w * u[k - 1], m_ + y[k - 1], c, a, ms=9, r=2, zorder=7)
        # what each is; and, while it is the one spoken of, what its walls are
        wall = at(t, say[i] + 0.5, 0.5) * out * (1 - at(t, say[2] - 0.3, 0.5) if i < 2 else 1.0)
        dim = a * (1 - 0.45 * (at(t, say[2] - 0.3, 0.5) if i < 2 else 0.0))
        if i == 2:                                           # the same misses, every one taken the same way
            k = int(np.searchsorted(d['v'], run))
            y = cy + 0.27 * d['way'][:k]
            m = y < cy + 1.75
            if k > 1:
                ax.plot((x0 + w * d['v'][:k])[m], y[m], color=RED, lw=2.6, ls=(0, (4, 3)), alpha=0.9 * a, zorder=4)
            lab(ax, x0 - 0.15, cy + 1.15, 'if all went one way', at(t, say[2] + 0.6, 0.5) * out, RED, 22, ha='right')
            lab(ax, x1, cy - 1.2, "one curve's misses, added up", a, WHITE, 24, ha='right')
            lab(ax, x1 + 0.25, cy, 'walls: far below\nwhat one way\nwould give', wall, YELLOW, 22, ha='left')
        else:
            if i == 0:
                lab(ax, cx, cy - 1.88, 'the primes of the square grid', dim, WHITE, 24)
            else:
                formula(ax, cx, cy - 1.88, [('remainder 1', TEAL), (' or ', WHITE), ('3', PINK), (', on dividing by 4', WHITE)], a=dim, size=24)
            lab(ax, cx, cy - 2.36, ('walls: twice the square root', 'walls: the square root')[i], wall, YELLOW, 22)
    lab(ax, 15.4, 8.45, 'examples, computed', 0.9 * at(t, own[0] + 0.7, 0.6) * out, GREY, 20, ha='right')


def draw(fig, t, B):
    ax = cam(fig)
    scene_open(fig, ax, t, B)
    if B.s(1) - 0.3 < t < B.s(3) + 1:
        scene_grids(ax, t, B)
        scene_walk(ax, t, B)
    if B.s(3) - 0.1 < t < B.s(4) + 1:
        scene_box(ax, t, B)
    if B.s(4) - 0.2 < t < B.s(5) + 1:
        scene_tower(ax, t, B)
    if B.s(5) - 0.4 < t < B.s(6) + 0.6:
        scene_hole(fig, ax, t, B)
    scene_dials(fig, ax, t, B)
    scene_row(ax, t, B)
    if B.s(8) - 0.1 < t < B.s(9) + 1:
        scene_layers(ax, t, B)
    if t > B.s(9) - 0.3:
        scene_seam(ax, t, B)
        scene_beam(ax, t, B)
        scene_even(ax, t, B)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - at(t, B.s(1) - 0.6, 0.6)))
