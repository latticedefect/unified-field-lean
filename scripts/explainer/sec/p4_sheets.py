"""A universe and its mirror. A universe is a bead on a line, its speed the height of a curve over the line; the curve is the hole's quadratic, so there
are three fates. Ours never turns; followed back by light's own clock it runs through the Bang onto a second sheet. Its whole history is one circle on a
ball and one torus, and gluing the two sheets together is one step at the prime two, which gives back the line it began on.

The viewer should come away knowing why the Bang need not be an end (the cliff belongs to the clock, not to the universe), what the two swaps are (half-turns
of one ball, half-period slides of one torus), where a temperature hides in empty space (a loop that closes for one clock and not for the other), and why
gluing the sheets adds a point in the middle of every cell.

One solution is drawn throughout: a'^2 = a^4 - K a^2 + 1, light and dark energy equal by the choice of units, K = 1.2 for ours (exaggerated), 2 for
Einstein's, 2.3 for the pair that turns.

Claims (T = theorem of the tree, C = classical, N = computed here, D = the drawing's choice; paths under Vendor/Whole unless they start elsewhere):
- in light's clock (conformal time) Einstein's equations with light, curvature and dark energy are: speed squared = a quadratic in the size squared -> T
  Dec24/GravityLaw/Friedmann.lean:40 einstein_iff_turning, :46 IsUniverse.deriv_sq; the units -> T Dec25/AeonCurve/Epochs.lean:34 constraint_iff_epoch
- a universe turns exactly where the curve meets the line -> T Friedmann.lean:58 IsUniverse.turns_iff; touching: the static universe -> T :82 static_universe_iff,
  Dec18/TurokCmHartnollMp/SheetSwap.lean:151 einstein_static_iff. Einstein's own universe of 1917 held dust; the tree's holds light -> said on screen.
  The speed is by light's clock (a' = da/d eta); by the ordinary clock its square is the same curve over the size squared
- two crossings: one universe recollapses and one bounces -> T Friedmann.lean:167 far_from_flat_universe_iff. Drawn: a = al sn(eta/al, al^4) and its reciprocal -> N
- it is the horizon curve of a hole at twice the distance -> T SheetSwap.lean:131 turning_kerr, Friedmann.lean:210 IsUniverse.turns_iff_horizon; Dec24/InversionPath/HoleJoin.lean:92
  turok_swap_is_inversion (p4_flip ends on that curve; not said again here)
- the two turning sizes multiply to a number without the curvature in it -> T SheetSwap.lean:61 turning_vieta (the product is r/lambda). They trade places under size -> 1/size, light and
  dark energy trade with them, and the law is unchanged -> T SheetSwap.lean:88 duality, Dec24/GravityLaw/Friedmann/Swaps.lean:168 einstein_inversion_iff, :190
  einstein_inversion_same_iff, HoleJoin.lean:92. The rectangle has the two sizes squared for sides; turned on its side it is the same rectangle -> N
- curvature here is that of a ball (K > 0): with a saddle's (K < 0) more of it lifts the curve -> the sign in the constraint; ours is drawn at K = 1.2, so some is left
- no crossing: no universe turns -> T Friedmann.lean:125 close_to_flat_universe_iff. Ours is on this side: measured curvature is under a third of the
  limit -> C (Planck 2018 with sound waves, arXiv 1807.06209: Omega_K = 0.001 +- 0.002, so under 0.005 at two sigma; the limit is 2 sqrt(Omega_r Omega_L) = 0.0159 -> N). Dust is left out; more dust only lifts the curve -> C. If dark energy is not constant this does not follow -> said
- by the ordinary clock (t = the integral of a) the size starts as sqrt(2t), straight up; by light's clock it starts as a straight line of slope one and passes
  smoothly through zero onto its own mirror image -> T (near the Bang) Dec24/GravityLaw/Friedmann/Solutions.lean:107 exists_two_sheeted, N. Light's clock ticks at the rate 1/size -> the definition of conformal time
- the metric depends on the square of the size only -> T Swaps.lean:28 flrw_neg, :40 einstein_neg_iff; the reversal through the Bang takes solutions to solutions -> T :121
  einstein_sheetSwap_iff, Friedmann.lean:220 IsUniverse.sheetSwap. At the Bang itself the metric vanishes: no theorem says what happens at that one moment
- that the other side is real: Boyle, Finn and Turok 2018 (arXiv 1803.08928), Boyle and Turok 2021 (2109.06204): a proposal,
  said as one. Their remark (ii): the Bang may be read as a mirror with conditions on it, or, by the method of images, as having a mirror universe on its other side; hence "take this
  seriously", not "real". Time runs away from the Bang on both sides -> theirs
- the size as a point of a ball (stereographic projection: nothing at the bottom, infinity on top) is Penrose's sky with w = a -> T Dec25/PenroseSky/Sky.lean sky; a = tan(phi/2) with phi =
  am(2 eta), so the history is one great circle, run round by light's clock -> N to 1e-15
- the three swaps a -> -a, 1/a, -1/a are half-turns about three perpendicular axes, and any two make the third -> T Dec26/HalfTurns/HalfTurns.lean:99 sky_crossM, :104 sky_sheetM, :109
  sky_dualM, :117 move_crossM, :133 move_sheetM, :153 move_dualM, :157 quaternion_relations, :224 aeon_swaps_are_half_turns. a -> -1/a is Penrose's crossover to a next aeon,
  a proposal too, said on screen -> T Dec25/AeonCurve/Crossover.lean epochPoint_crossover; p5_aeon goes on from here
- the size is doubly periodic in light's clock, so it lives on a torus -> C (Jacobi's sn; Boyle and Turok eq. 5), N: periods 4.514 and 3.319 i at K = 1.2, checked to 1e-20. On the torus the three swaps are the
  three half-period slides: across -1/a, up 1/a, both -a -> T Crossover.lean:197 epochPoint_sheet, HalfTurns.lean:214 epochPoint_dual, N to 1e-20. Gold: the size has positive real part; purple: negative; brighter: larger
- the heat: the ordinary clock is the integral of the size along a path in light's clock; round the pole at infinite size it changes by 2 pi i over the final rate of
  expansion, for loops in the plane of light's clock, whatever their shape, so it is defined only up to that step: a temperature, H/2 pi -> Boyle and Turok eq. (8), (9); C (Gibbons and Hawking, Phys. Rev. D 15, 2738, 1977); N: the loop integral is 2 pi i to 1e-20.
  Round the torus's own two loops, real time and imaginary time, the shift is half a step, pi i -> N (not said, not drawn)
  It is this step, not the imaginary period of light's clock, that is the temperature. The tree has no theorem on it; its thermal circle is Nov08/FlipTemperature.lean
- a slide by half a period in both directions changes the sheet; gluing by it gives a torus joined to the first by a step at two -> T SheetSwap.lean:101 sheet_quotient_isogenous, :108
  curves_isogenous (the modular polynomial of level two vanishes), Crossover.lean:205 (order two), N: j = 5927.04 and 379.6416. The Bangs of both sheets make the grid with a point in the middle of every cell; the old
  grid is one of the three twice-as-sparse grids inside it -> C
- what is left is the size squared: its curve is Legendre's -> T Vendor/Whole/Dec14/CMCorners/CMCorners.lean:388 legendreCurve, SheetSwap.lean:108 curves_isogenous
- the crossings of ours: K/2 +- i sqrt(1 - K^2/4) = 0.6 +- 0.8 i, a mirror pair off the line -> T SheetSwap.lean:144 close_to_flat_iff, N
- the ordinary clock's height in the picture is its imaginary part alone, one equal step for each lap -> N (the residue); its real part comes back -> C
Changed from the last cut: the section is new.
"""
from engine import cue as word_at
from kit import *
from p4_join import crossing, lifted, stars
from sec.p4_flip import cosmos, flip_arrow, lab

TITLE = 'A universe and its mirror'
BEATS = [
    ("Why did Einstein's universe stand still? Along this line runs a universe's size, squared. The height of the curve is how fast it grows, by light's "
     "own clock, squared. Where they touch, it doesn't.", 0.2),
    ("Add curvature of a ball's kind, and the curve dips. Under the line no speed will do, so there are two universes now. One bursts out, slows, and "
     "falls back. The other falls in from far away, and bounces.", 0.2),
    ("Their turning points are partners. As one grows, the other shrinks: multiplied, they never change. So let them trade places. Small for large, "
     "light for dark energy, and the law reads the same.", 0.6),
    ("Take some of that curvature away, and the curve lifts off the line. Nothing can stop this universe. Ours, if dark energy stays as it is, is one of "
     "these, as far as anyone can measure.", 0.2),
    ("So run it back. By an ordinary clock, it starts at the foot of a cliff. But light keeps its own time, and that ticks faster the smaller the world "
     "is. By light's clock the cliff is a straight line, and it runs right through zero.", 0.2),
    ("Below zero, the size is negative. Einstein's equations only see its square, so they carry on. Latham Boyle and Neil Turok propose we take this "
     "seriously: a second sheet, our mirror image, on the far side of the Bang.", 0.7),
    ("Put every size on a ball: nothing at the bottom, infinity on top. The history is one circle: up our side, and down the other. To change sheets is "
     "half a turn. To trade small for large is another. And a third brings you home: Penrose's step to the next universe.", 0.2),
    ("Now let light's clock run in imaginary time too. The size repeats that way as well. So the whole history lives on a torus: real time round the "
     "ring, imaginary time round the tube.", 0.2),
    ("And there's heat in it. Circle the point at infinity. Light's clock comes back to where it was. The ordinary clock doesn't: it has moved by an "
     "imaginary step, the same on every lap. So its imaginary time is a ring, and even empty, endless space is warm.", 0.7),
    ("Unroll the torus. To change sheets is to slide, half way across and half way up. So glue the sheets together. Our grid of Bangs gets a new point "
     "in the middle of every cell, where the mirror's Bangs were. That's one step at the prime two.", 0.2),
    ("What's left, when a size and its mirror are the same? The size, squared: the line we began on. And our side has no crossings on the line. They "
     "have stepped off it, one up, one down. So where are they?", 0.9),
]

OURS, MIRROR = GOLD, PURPLE
LILAC = '#b38fd0'                                              # the mirror's purple, light enough for letters
XB, SA, Y0 = 5.4, 2.6, 3.0                                     # the Bang on the line, one unit of size squared, the line: p4_join.crossing at K = 2
KA = 0.62 * SA * SA
KUS, KFAR = 1.2, 2.3


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


# =============================================================================================================== the solution

def agm_K(m):
    a, b = 1.0, math.sqrt(1 - m)
    for _ in range(40):
        a, b = (a + b) / 2, math.sqrt(a * b)
    return math.pi / 2 / a


W1, W2 = 2 * agm_K((2 + KUS) / 4), 2 * agm_K((2 - KUS) / 4)     # the two periods: real, and imaginary (times i)


def size(x, y=0.0):
    """The size a at the complex moment x + i y of light's clock, K = 1.2: a = tan(am(2 eta)/2)."""
    from scipy.special import ellipj
    m = (2 + KUS) / 4
    s, c, d, _ = ellipj(2 * np.asarray(x, float), m)
    s1, c1, d1, _ = ellipj(2 * np.asarray(y, float), 1 - m)
    D = c1 ** 2 + m * s ** 2 * s1 ** 2
    S, C = (s * d1 + 1j * c * d * s1 * c1) / D, (c * c1 - 1j * s * d * s1 * d1) / D
    with np.errstate(divide='ignore', invalid='ignore'):
        return S / (1 + C)


AL2 = (KFAR - math.sqrt(KFAR ** 2 - 4)) / 2                     # the smaller turning size squared at K = 2.3; the larger is 1/AL2
FAR = 2 * agm_K(AL2 ** 2) * math.sqrt(AL2)                      # from Bang to crunch, by light's clock


def far_size2(tau):
    from scipy.special import ellipj
    return AL2 * ellipj(np.asarray(tau, float) / math.sqrt(AL2), AL2 ** 2)[0] ** 2


@lru_cache(maxsize=1)
def history():
    """Our universe from the Bang: light's clock, the size, and the ordinary clock (the integral of the size)."""
    e = np.linspace(0, W1 / 2 - 0.12, 1600)
    a = np.real(size(e))
    t = np.concatenate([[0], np.cumsum((a[1:] + a[:-1]) / 2 * np.diff(e))])
    return e, a, t


# ====================================================================================================== the line and its curve

XL = lambda A: XB + SA * np.asarray(A, float)
f_ = lambda A, K: A * A - K * A + 1
YL = lambda A, K: Y0 + KA * f_(np.asarray(A, float), K)


def turns(K):
    d = math.sqrt(max(0.0, K * K / 4 - 1))
    return K / 2 - d, K / 2 + d


def bead(ax, A, K, col, a, bar=1.0, world=1.0, z=7):
    """A universe on the line: its size squared is the place, the bar its speed squared, and the little ball its size."""
    if a <= 0 or A > 4.15:
        return
    x = float(XL(A))
    h = max(0.0, float(f_(A, K)))
    if bar > 0:
        top = min(8.4, Y0 + KA * h)
        ax.plot([x, x], [Y0, top], color=GREEN, lw=7, alpha=0.85 * a * bar, solid_capstyle='butt', zorder=z - 2)
    if world > 0:
        cosmos(ax, x, Y0 - 1.12, 0.10 + 0.50 * math.sqrt(max(A, 0)), a * world, col=col)
    glowdot(ax, x, Y0, col, a, ms=15, zorder=z)


def two_places(ax, xa, xb, xm, y, u, a, lift=0.95, arrow_a=1.0, ms=15):
    """Turok's swap: two things on a line, blue the small and gold the large, on either side of the yellow mark; at u = 1 they have traded places.
    p5_glue may use this together with `product`."""
    if a <= 0:
        return
    s = math.sin(math.pi * u)
    e = ease(u)
    flip_arrow(ax, (xa, y + 0.18), (xb, y + 0.18), a * arrow_a, rad=-0.55, color=WHITE, lw=3.4, head=26, z=6)
    ax.plot([xm, xm], [y - 0.38, y + 0.38], color=YELLOW, lw=4, alpha=a, zorder=6.2, solid_capstyle='round')
    for x0, x1, col, sg in ((xa, xb, BLUE, 1), (xb, xa, GOLD, -1)):
        glowdot(ax, lerp(x0, x1, e), y + sg * lift * s, col, a, ms=ms, zorder=7.5)


def product(ax, cx, cy, small, large, sc, u, a):
    """The product of the two, as a rectangle with one side for each: trading them turns it on its side, and its area is the same."""
    if a <= 0:
        return
    th = math.pi / 2 * ease(u)
    c, s = math.cos(th), math.sin(th)
    w, h = large * sc / 2, small * sc / 2
    P = np.array([(-w, -h), (w, -h), (w, h), (-w, h)]) @ np.array([[c, s], [-s, c]]) + (cx, cy)
    ax.add_patch(mp.Polygon(P, closed=True, fc=TEAL, ec='none', alpha=0.45 * a, zorder=5))
    for i, col in ((0, GOLD), (2, GOLD), (1, BLUE), (3, BLUE)):
        p, q = P[i], P[(i + 1) % 4]
        ax.plot([p[0], q[0]], [p[1], q[1]], color=col, lw=6, alpha=a, solid_capstyle='round', zorder=5.5)


def curvature(t, B):
    c = lambda i, f: cue(B, i, f)
    return keyed(t, [(c(1, 'Add curvature') + 0.3, 2.0), (c(1, 'the curve dips') + 0.7, KFAR), (B.s(2) + 0.1, KFAR), (c(2, 'As one grows') - 0.35, 2.04), (c(2, 'As one grows') + 0.1, 2.04), (c(2, 'multiplied') - 0.1, 2.43),
                     (c(2, 'multiplied') + 0.1, 2.43), (c(2, 'So let') - 0.1, 2.2), (B.s(3) + 0.1, 2.2), (c(3, 'lifts off') + 0.7, KUS)])


def the_line(fig, t, B):
    """Beats 0 to 3: the bead, the curve, the three fates, and the trade."""
    a = 1 - at(t, B.s(4) - 0.15, 0.8)
    if a <= 0:
        return
    ax = cam(fig, zorder=1)
    c = lambda i, f: cue(B, i, f)
    if t < 0.75:
        crossing(ax, gap=0.0)
        return
    K = curvature(t, B)
    go = at(t, 0.75, 1.0)
    A = np.linspace(0, 4.2, 700)
    y = YL(A, K)
    ax.plot([lerp(2.0, XB, go), lerp(14.0, 15.6, go)], [Y0, Y0], color=GREY, lw=2.0, alpha=0.8 * a, zorder=2)
    m = y < lerp(8.0, 8.4, go)
    glow(ax, XL(A)[m], y[m], WHITE, a, lw=3.0 + 1.6 * math.sin(math.pi * float(np.clip((t - c(2, 'the law reads')) / 1.1, 0, 1))), zorder=3)
    B0 = np.linspace(-0.2, 0, 40)                              # the part of the shared picture beyond the Bang goes out
    if go < 1:
        glow(ax, XL(B0)[YL(B0, K) < 8], YL(B0, K)[YL(B0, K) < 8], WHITE, a * (1 - go), lw=3.0, zorder=3)
    bang = a * at(t, c(0, 'Along this line') - 0.1, 0.7)
    ax.plot([XB, XB], [Y0 - 0.22, min(8.3, float(YL(0, K)))], color=RED, lw=2.4, ls=(0, (4, 4)), alpha=0.8 * bang, zorder=2.6)
    lab(ax, XB - 0.25, 7.65, 'the Bang', bang * (1 - at(t, c(2, 'As one') - 0.4, 0.5) * (1 - at(t, B.s(3), 0.5))), RED, 26, ha='right')
    arrow(ax, 14.7, Y0, 15.65, Y0, bang, GREY, lw=2.2, head=20)
    lab(ax, 14.4, Y0 + 0.42, 'size, squared', bang * (1 - at(t, c(1, 'the curve dips'), 0.5)), WHITE, 24)
    r1, r2 = turns(K)
    # beat 0: one bead at the touching point; then it samples the line
    if t < c(1, 'the curve dips') + 0.8:
        q = keyed(t, [(c(0, 'Along this line') + 0.1, 1.0), (c(0, 'size, squared') - 0.5, 0.10), (c(0, 'The height') + 0.55, 1.95), (c(0, 'squared. Where') - 0.55, 1.95), (c(0, 'squared. Where') + 0.25, 0.42),
                      (c(0, 'they touch') + 0.05, 1.0)])
        w = at(t, c(0, 'Einstein') - 0.1, 0.7)
        fade = 1 - at(t, c(1, 'the curve dips') + 0.1, 0.6)
        glowdot(ax, float(XL(1)), Y0, BLUE, a * (1 - at(t, 0.9, 0.7)), ms=14, zorder=5)
        bead(ax, q, K, GOLD, a * fade, bar=at(t, c(0, 'The height') - 0.1, 0.5), world=w)
        hb = a * fade * at(t, c(0, 'how fast') - 0.1, 0.5) * (1 - at(t, c(0, 'squared. Where') - 0.45, 0.3))
        lab(ax, float(XL(q)) + 0.3, Y0 + 0.40 * KA * max(0.0, float(f_(q, K))), 'speed, squared', hb, GREEN, 26, ha='left')
        lab(ax, float(XL(1)), 1.02, "Einstein's kind, with light in place of his dust", a * fade * at(t, c(0, "Where they") - 0.2, 0.5) * (1 - at(t, B.s(1) + 0.2, 0.5)), GREY, 22)
    # beat 1: no speed under the line; two universes
    dip = a * at(t, c(1, 'Under the line') - 0.2, 0.6) * (1 - at(t, B.s(3) + 0.3, 0.7))
    if dip > 0 and K > 2:
        u = np.linspace(r1, r2, 120)
        ax.fill_between(XL(u), YL(u, K), Y0, color=RED, alpha=0.34 * dip, lw=0, zorder=2.4)
        ax.plot(XL([r1, r2]), [Y0, Y0], color=RED, lw=6, alpha=0.75 * dip, zorder=2.8, solid_capstyle='butt')
    pt_ = t - c(1, 'Under the line') + 0.55
    pb = a * at(pt_, 0, 0.3) * (1 - at(t, c(1, 'so there are') + 0.35, 0.5))
    if pb > 0:                                                 # a universe tries to go in under the curve; there is no speed for it there
        q = keyed(pt_, [(0.0, 2.35), (1.0, r2), (1.35, r2 - 0.13), (1.6, r2 + 0.03), (1.9, r2 - 0.09), (2.2, r2)])
        bead(ax, q, K, WHITE, pb)
    two = a * at(t, c(1, 'two universes') - 0.2, 0.5)
    run = 1 - at(t, B.s(2) - 0.3, 0.6)
    t1, t2 = t - c(1, 'One bursts') + 0.1, t - c(1, 'other falls') + 0.35
    if two > 0 and run > 0:
        sp = FAR / 3.0
        bead(ax, float(far_size2(sp * (t1 % 3.0))) if t1 > 0 else float(r1) * (1 - at(t1, -0.45, 0.45)), K, BLUE, two * run)
    if two > 0 and run > 0:
        sp = FAR / 3.2
        A2 = 1 / max(1e-6, float(far_size2(sp * ((t2 + 0.55) % 3.2)))) if t2 > 0 else r2 + 3.0 * at(t2, -0.8, 0.8)
        bead(ax, A2, K, GOLD, two * run)
    # beat 2: the two turning points are partners
    pa = a * at(t, B.s(2) - 0.2, 0.6) * (1 - at(t, B.s(3) + 0.1, 0.6))
    if pa > 0 and K > 2.0001:
        tr = float(np.clip((t - c(2, 'trade places') + 0.25) / 1.9, 0, 1))
        for q in (0.22, 0.34, 0.80, 0.9):                       # everything on the line goes to its reciprocal
            for s0, s1 in ((q, 1 / q), (1 / q, q)):
                z = lerp(s0, s1, ease(tr))
                if z < 4.0 and at(t, c(2, 'So let') - 0.2, 0.4) > 0:
                    ax.plot([float(XL(z))], [Y0 + (0.5 if s0 < 1 else -0.5) * math.sin(math.pi * tr)], 'o', ms=8, color=GREY, alpha=0.8 * pa * at(t, c(2, 'So let') - 0.2, 0.4), mec='none', zorder=6)
        two_places(ax, float(XL(r1)), float(XL(r2)), float(XL(1)), Y0, tr, pa, arrow_a=at(t, c(2, 'So let') - 0.1, 0.5))
        pr = pa * at(t, c(2, 'As one') - 0.5, 0.6)
        product(ax, 13.75, 6.15, r1, r2, 1.62, tr, pr)
        lab(ax, 13.75, 4.1, 'same area', pr * at(t, c(2, 'multiplied') - 0.1, 0.5), TEAL, 28)
        g = at(t, c(2, 'light for') - 0.35, 0.5) * pa
        v = ease((t - c(2, 'light for') - 0.15) / 1.3)
        x0, x1 = 5.7, 11.4
        lab(ax, lerp(x0, x1, v), 1.22 + 0.30 * math.sin(math.pi * v), 'light', g, YELLOW, 28)
        lab(ax, lerp(x1, x0, v), 1.22 - 0.30 * math.sin(math.pi * v), 'dark energy', g, LILAC, 28)
    # beat 3: nothing stops this one
    free = a * at(t, c(3, 'lifts off') + 0.1, 0.6)
    if free > 0:
        s = t - c(3, 'Nothing') + 0.45
        e = 0.62 * (s % 3.35) if s > 0 else 0.0
        q = float(np.real(size(min(e, W1 / 2 - 0.05)))) ** 2
        bead(ax, q, K, OURS, free)
        o = free * at(t, c(3, 'Ours') - 0.1, 0.5)
        if q < 3.2:
            lab(ax, float(XL(q)) + 0.3 + 0.55 * math.sqrt(q), Y0 - 1.15, 'ours', o, OURS, 32, ha='left')
        lab(ax, 0.6, 4.9, 'light, curvature,\ndark energy only;\ncurvature\nexaggerated', free * at(t, c(3, 'Nothing') + 0.3, 0.6), GREY, 22, ha='left')


# ====================================================================================================== beats 4 and 5: the two clocks

ZC, SY = 4.45, 1.12                                            # where the size is zero; one unit of size


def clocks(fig, t, B):
    a = at(t, B.s(4) - 0.1, 0.7) * (1 - at(t, B.s(6) - 0.35, 0.7))
    if a <= 0:
        return
    ax = cam(fig, zorder=1)
    c = lambda i, f: cue(B, i, f)
    e, s, tt = history()
    u = at(t, c(4, "By light's clock") - 0.25, 2.1)             # from the ordinary clock to light's
    xb = lerp(3.2, 8.0, u)
    Xof = lambda E: xb + (1 - u) * 4.9 * np.interp(E, e, tt) + u * 3.05 * np.asarray(E, float)
    m = s < 3.35
    x, y = Xof(e[m]), ZC + SY * s[m]
    horn = at(t, c(5, 'so they carry on') - 0.5, 1.5)
    ln = a * (1 - 0.75 * horn)
    ax.plot([0.6, 15.4], [ZC, ZC], color=GREY, lw=2, alpha=0.7 * a * (1 - horn), zorder=2)
    lab(ax, 15.3, ZC - 0.42, 'time', a * (1 - horn), GREY, 24, ha='right')
    lab(ax, xb - 0.3, ZC - 0.42, 'zero size', a * at(t, c(4, 'it starts at') - 0.1, 0.5) * (1 - at(t, c(4, 'and it runs') - 0.3, 0.4)), RED, 24, ha='right')
    if horn < 1:
        glow(ax, x, y, OURS, ln, lw=4, zorder=4)
    # run it back: the bead comes down to the foot of the cliff
    back = keyed(t, [(c(4, 'So run') + 0.2, 1.0), (c(4, 'at the foot') + 0.1, 0.0)])
    E0 = float(np.interp(back ** 1.0, [0, 1], [0, e[m][-1]]))
    if t < c(4, "By light's clock") + 1.7:
        glowdot(ax, float(Xof(E0)), ZC + SY * float(np.interp(E0, e, s)), WHITE, a * (1 - at(t, c(4, "By light's clock") + 1.0, 0.6)), ms=14, zorder=8)
    cl = a * at(t, c(4, 'at the foot') - 0.1, 0.5) * (1 - at(t, c(4, "By light's clock") + 0.1, 0.6))
    ax.plot([xb, xb], [ZC, ZC + 1.9], color=RED, lw=5, alpha=0.75 * cl, zorder=3.6)
    lab(ax, xb - 0.3, ZC + 1.0, 'cliff', cl, RED, 28, ha='right')
    # light's ticks: evenly spaced by its own clock
    tk = a * at(t, c(4, 'But light') - 0.1, 0.6) * (1 - at(t, c(5, "Einstein's equations") - 0.2, 0.6))
    if tk > 0:
        n = (t - c(4, 'But light')) / 2.6 * 24
        for j in range(0, 23):
            if j > n:
                break
            E = 0.10 * j
            if E > e[m][-1]:
                break
            xx, yy = float(Xof(E)), ZC + SY * float(np.interp(E, e, s))
            new = max(0.0, 1 - (n - j) / 4)
            ax.plot([xx, xx], [ZC, yy], color=GREEN, lw=2.0 + 2 * new, alpha=0.55 * tk, zorder=3)
            ax.plot([xx], [yy], 'o', ms=8 + 5 * new, color=GREEN, alpha=tk, mec='none', zorder=6)
        lab(ax, lerp(5.2, 10.6, u), lerp(1.6, 2.2, u), "ticks of light's clock", tk * at(t, c(4, 'its own time') - 0.2, 0.5) * (1 - at(t, c(4, 'and it runs') - 0.1, 0.4)), GREEN, 28)
    # the straight line through zero, and the other sheet
    st = a * at(t, c(4, 'is a straight') - 0.2, 0.7) * (1 - at(t, c(5, 'Below') + 0.2, 0.6))
    if st > 0:
        k = 1.25 * at(t, c(4, 'is a straight') - 0.1, 0.9)
        ax.plot([xb, xb + 3.05 * k], [ZC, ZC + SY * k], color=WHITE, lw=2.4, ls=(0, (5, 4)), alpha=st, zorder=5)
        ax.plot([xb, xb - 3.05 * k], [ZC, ZC - SY * k], color=WHITE, lw=2.4, ls=(0, (5, 4)), alpha=st, zorder=5)
    th = at(t, c(4, 'and it runs right') - 0.1, 1.9)
    if th > 0:
        k = max(2, int(th * m.sum()))
        X2, Y2 = 2 * xb - x[:k], 2 * ZC - y[:k]
        if horn < 1:
            glow(ax, X2, Y2, MIRROR, ln, lw=4, zorder=4)
        if th < 1:
            glowdot(ax, X2[-1], Y2[-1], WHITE, a, ms=14, zorder=8)
    lab(ax, 5.6, 1.7, 'negative size', a * at(t, c(5, 'Below') + 0.1, 0.5) * (1 - at(t, c(5, 'only see') - 0.1, 0.5)), LILAC, 28)
    if horn > 0:
        horns(ax, t, B, e[m], s[m], a, horn)


def horns(ax, t, B, e, s, a, sweep):
    """The two sheets: space as a circle whose radius is the size without its sign, along light's clock."""
    c = lambda f: cue(B, 5, f)
    yaw = 0.34 * sweep + 0.05 * math.sin(0.5 * t)
    S = Scene3(rot3(yaw, 0.20 * sweep), 8.0, ZC, 1.0)
    k = np.linspace(0, len(e) - 1, 46).astype(int)
    X, R = 3.05 * e[k], SY * s[k]
    ph = np.linspace(math.pi / 2, math.pi / 2 + 2 * math.pi * max(sweep, 0.02), 57)
    for sg, col in ((1, OURS), (-1, MIRROR)):
        S.surface(np.repeat(sg * X[:, None], len(ph), 1), sg * R[:, None] * np.sin(ph)[None], R[:, None] * np.cos(ph)[None], col, a=0.55, ambient=0.40, spec=0.25)
    S.draw(ax, a, zorder=3)
    q = np.linspace(0, 2 * math.pi, 90)
    for sg, col in ((1, '#ffe2a0'), (-1, '#d9c2ea')):           # rings of galaxies, leaving the Bang on both sides
        for j in range(5):
            E = ((0.17 * (t - B.s(5)) + j / 5) % 1.0) * e[-1]
            r = SY * float(np.interp(E, e, s))
            P = S.project(np.column_stack([np.full(90, sg * 3.05 * E), sg * r * np.sin(q), r * np.cos(q)]))
            f = min(1.0, 5 * (1 - E / e[-1])) * a * at(sweep, 0.6, 0.4)
            ax.plot(P[:, 0], P[:, 1], color=col, lw=2.4, alpha=0.8 * f, zorder=5)
            g = P[::9]
            ax.scatter(g[:, 0], g[:, 1], s=30, color=[(*rgb(col), f)], lw=0, zorder=5.5)
    b = S.project(np.zeros((1, 3)))[0]
    glowdot(ax, b[0], b[1], RED, a * sweep, ms=12, zorder=8)
    lab(ax, b[0], b[1] - 0.75, 'the Bang', a * at(t, c('propose') - 0.2, 0.5), RED, 26)
    lab(ax, 8.0, 0.98, 'schematic', a * at(t, c('Latham') - 0.1, 0.5), GREY, 20)
    lab(ax, 11.6, 0.98, 'our side', a * at(t, c('a second') - 0.3, 0.5), OURS, 30)
    lab(ax, 4.4, 0.98, 'its mirror', a * at(t, c('our mirror') - 0.2, 0.5), LILAC, 30)
    lab(ax, 8.0, 8.1, 'proposed: Boyle, Finn, Turok, 2018', a * at(t, c('propose') - 0.2, 0.6), WHITE, 26)


# ====================================================================================================== beat 6: every size on a ball

BX, BY, BR = 8.0, 4.45, 2.85


def on_ball(a, arg=0.0):
    """The size |a| e^(i arg) on the unit ball: nothing at the bottom, infinity on top, our sizes to the right, the mirror's to the left."""
    f = 2 * np.arctan(np.asarray(a, float))
    return np.stack([np.sin(f) * np.cos(arg), -np.cos(f), np.sin(f) * np.sin(arg)], -1)


def turn(axis, w):
    c, s = math.cos(w), math.sin(w)
    return {'y': np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]]), 'x': np.array([[1, 0, 0], [0, c, -s], [0, s, c]]), 'z': np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])}[axis]


def ball(fig, t, B):
    a = at(t, B.s(6) - 0.2, 0.7) * (1 - at(t, B.s(7) + 0.2, 0.9))
    if a <= 0:
        return
    ax = cam(fig, zorder=1)
    c = lambda f: cue(B, 6, f)
    V = rot3(-0.52 * at(t, c('To change') - 1.0, 1.2) * (1 - at(t, B.s(7) - 0.4, 0.8)), 0.30 * at(t, c('To change') - 1.0, 1.2) * (1 - at(t, B.s(7) - 0.4, 0.8)))
    w1, w2, w3 = (math.pi * at(t, c(f) + d, 1.35) for f, d in (('is half a turn', -0.35), ('is another', -0.85), ('brings you home', -0.45)))
    M = turn('z', w3) @ turn('x', w2) @ turn('y', w1)
    P = lambda q: np.asarray(q) @ M.T @ V.T * BR + (BX, BY, 0)
    N = lambda q: np.asarray(q) @ V.T * BR + (BX, BY, 0)
    ax.add_patch(mp.Circle((BX, BY), BR, fc='#0f1522', ec=DIM, lw=1.8, alpha=a, zorder=2))
    th, ph, mg = stars()                                       # the stars of Penrose's sky
    q = P(np.stack([np.sin(th) * np.cos(ph), np.cos(th), np.sin(th) * np.sin(ph)], -1))
    col = np.ones((len(mg), 4))
    col[:, 3] = np.where(q[:, 2] > 0, 0.50, 0.12) * a * at(t, c('To change') - 1.2, 1.0)
    ax.scatter(q[:, 0], q[:, 1], s=3 + 26 * mg, c=col, lw=0, zorder=2.5)
    # the sizes: a ruler under the ball, thrown onto it from the top
    ru = a * (1 - at(t, c('The history') + 0.4, 0.8))
    if ru > 0:
        yb = BY - BR
        g = at(t, B.s(6) - 0.1, 0.9)
        ax.plot([BX - 8 * g, BX], [yb, yb], color=MIRROR, lw=4, alpha=ru, zorder=3)
        ax.plot([BX, BX + 8 * g], [yb, yb], color=OURS, lw=4, alpha=ru, zorder=3)
        top = (BX, BY + BR)
        v = (t - c('on a ball') + 0.35) / 2.9
        A = 0.12 * math.exp(5.2 * float(np.clip(v, 0, 1)))       # the ray sweeps from nothing to infinity
        ra = ru * at(t, c('on a ball') - 0.35, 0.3) * (1 - at(v, 1.0, 0.1))
        for sg, cl in ((1, OURS), (-1, MIRROR)):
            z = on_ball(A)
            h = (BX + sg * BR * z[0], BY + BR * z[1])
            ax.plot([top[0], BX + sg * 2 * BR * A], [top[1], yb], color=WHITE, lw=2.0, alpha=0.8 * ra, zorder=3.5)
            glowdot(ax, h[0], h[1], cl, ra, ms=13, zorder=8)
            f = np.linspace(0, 2 * math.atan(A) if v > 0 else 0, 100)
            glow(ax, BX + sg * BR * np.sin(f), BY - BR * np.cos(f), cl, a * at(t, c('on a ball') - 0.35, 0.3) * (1 - at(t, c('The history'), 0.3)), lw=4.4, zorder=5)
            for k in (0.5, 1.0):
                ax.plot([BX + sg * 2 * BR * k] * 2, [yb - 0.12, yb + 0.12], color=GREY, lw=2.4, alpha=ru, zorder=3.2)
    # the history: one great circle
    hi = a * at(t, c('The history') - 0.2, 0.4)
    if hi > 0:
        f = np.linspace(0, math.pi, 90)
        for sg, cl in ((1, OURS), (-1, MIRROR)):
            k = P(np.stack([sg * np.sin(f), -np.cos(f), 0 * f], -1))
            for on, z, al in ((k[:, 2] >= -1e-6, 5, 1.0), (k[:, 2] < 1e-6, 2.8, 0.5)):
                glow(ax, np.where(on, k[:, 0], np.nan), np.where(on, k[:, 1], np.nan), cl, hi * al, lw=4.4, zorder=z)
        tr = (t - c('up our side') + 0.35) / 3.0
        if tr > 0:
            E = (min(tr, 1.0) if t < c('To change') else 1.0 + 0.16 * (t - c('To change'))) * W1
            z = complex(size(E % W1)) if abs((E % W1) - W1 / 2) > 1e-3 else 1e6
            b = P(on_ball(z.real if isinstance(z, complex) else z))
            glowdot(ax, b[0], b[1], WHITE, hi * (1 if b[2] > -0.1 else 0.5), ms=15, zorder=8)
    # nothing, and infinity; they are carried by the turns
    for q, nm, cl, w in (((0, -1, 0), 'nothing', RED, c('nothing at')), ((0, 1, 0), 'infinity', YELLOW, c('infinity on'))):
        k = P(q)
        g = a * at(t, w - 0.15, 0.5)
        glowdot(ax, k[0], k[1], cl, g, ms=12, zorder=7)
        sd = at(t, c('To change') - 0.9, 0.6)                  # beside the axis, once there is one
        lab(ax, k[0] - 1.05 * sd, k[1] + (0.45 if k[1] > BY else -0.48), nm, g * (1 - at(t, B.s(7) - 0.5, 0.5)), cl, 26)
    lab(ax, BX + BR + 0.4, BY + 0.6, 'our side', hi * at(t, c('up our side') - 0.1, 0.4) * (1 - at(t, c('To change') - 0.4, 0.5)), OURS, 28, ha='left')
    lab(ax, BX - BR - 0.4, BY + 0.6, 'its mirror', hi * at(t, c('and down') - 0.1, 0.4) * (1 - at(t, c('To change') - 0.4, 0.5)), LILAC, 28, ha='right')
    # the three axes, each lit for its own half-turn
    L = 1.30
    for d, w, on, nm, side in (((0, 1, 0), w1, c('To change'), 'change sheets', (12.0, 7.6)), ((1, 0, 0), w2, c('To trade'), 'small for large', (12.0, 5.1)),
                               ((0, 0, 1), w3, c('And a third'), "Penrose's step\n(proposed)", (12.0, 2.6))):
        g = a * at(t, on - 0.35, 0.5) * (1 - at(t, B.s(7) - 0.4, 0.6))
        if g <= 0:
            continue
        k = N(np.array([np.array(d) * L, np.array(d) * 1.0, -np.array(d) * 1.0, -np.array(d) * L], float))
        act = 1.0 if 0 < w < math.pi else 0.0
        for i, j, z in ((0, 1, 9), (2, 3, 1.5)):
            ax.plot(k[[i, j], 0], k[[i, j], 1], color=mix('#8b91a0', WHITE, act), lw=4 + 3 * act, alpha=g * (0.55 + 0.45 * act), zorder=z, solid_capstyle='round')
        if d == (0, 0, 1):
            ax.plot([k[0, 0]], [k[0, 1]], 'o', ms=9 + 4 * act, color=mix('#8b91a0', WHITE, act), alpha=g, zorder=9.2)
        lab(ax, side[0], side[1], nm, g * (0.55 + 0.45 * max(act, float(w == 0))), WHITE, 28, ha='left')


# ====================================================================================================== beats 7 to 9: the torus and the plane

TR, Tr = 2.15, 0.86


def paint(z, glued=0.0):
    """The colour of a size: gold on our side, purple on the other, brighter the larger, with a faint line at every doubling."""
    r = np.abs(z)
    b = r / (1 + r)
    side = 0.5 + 0.5 * np.tanh(9 * np.real(z) / np.maximum(r, 1e-9))
    col = side[..., None] * rgb('#f0b64c') + (1 - side[..., None]) * rgb('#9d74c4')
    if glued > 0:
        col = lerp(col, np.broadcast_to(rgb('#7fc3a0'), col.shape), glued)
    ring_ = 0.5 + 0.5 * np.cos(2 * math.pi * np.log2(np.maximum(r, 1e-9)))
    return np.clip(col * (0.10 + 0.86 * b + 0.10 * ring_ ** 6 * (1 - b))[..., None], 0, 1)


@lru_cache(maxsize=2)
def skin_colours(nu=96, nv=48):
    u, v = (np.arange(nu) + 0.5) / nu, (np.arange(nv) + 0.5) / nv - 0.5
    U, V = np.meshgrid(u, v, indexing='ij')
    return paint(size(U * W1, V * W2))


def tpoint(u, v, c1=1.0, c2=1.0, sig=0.0, lift=0.0, sx=1.0, sz=1.0):
    """The point of the torus at the real time u and the imaginary time v (in periods), Bang at the outer rim; c1, c2 -> 0 unroll the ring and the tube
    about the front, u = 1/2 - sig/2 pi... For c1 = 1 the ring is turned by sig."""
    u, v = np.asarray(u, float), np.asarray(v, float)
    f, th = 2 * math.pi * v, 2 * math.pi * u + sig
    c1, c2 = max(c1, 1e-4), max(c2, 1e-4)
    rho, z = (Tr / c2) * (np.cos(c2 * f) - 1), (Tr / c2) * np.sin(c2 * f)
    Ro = TR + Tr
    Rc = Ro / c1
    nr, nz = np.cos(c2 * f), np.sin(c2 * f)
    x = (Rc + rho + lift * nr) * np.sin(c1 * th)
    y = -(Rc + rho + lift * nr) * np.cos(c1 * th) + Rc - Ro
    return np.stack([sx * x, y, sz * (z + lift * nz)], -1)


def torus(fig, t, B):
    s7, s9 = B.s(7), B.s(9)
    a = at(t, s7 + 0.25, 1.0) * (1 - at(t, s9 + 1.75, 0.45))
    if a <= 0:
        return
    c = lambda i, f: cue(B, i, f)
    un = at(t, s9 - 0.15, 1.0), at(t, s9 + 0.45, 1.25)          # open the ring's cut, then the tube's
    zoom = at(t, B.s(8) + 0.2, 1.8) * (1 - at(t, s9 - 0.7, 1.0))
    grow = at(t, s7 + 0.25, 1.5)
    tilt = -1.02 * at(t, s7 + 0.8, 1.8)
    pit = lerp(tilt, -math.pi / 2, un[0])
    sig = keyed(t, [(c(7, 'So the whole') + 0.2, 0.0), (B.s(8) + 1.6, -math.pi)]) + 0.0
    if t < c(7, 'So the whole') + 0.2:
        sig = 0.0
    pit = lerp(pit, -1.30, zoom)
    cx, cy = lerp(8.0, 4.75, zoom), 4.5
    ax = cam(fig, zorder=1)
    # the unrolled tile must be as wide and as high as its two periods
    W, H = SP * W1, SP * W2
    sx, sz = lerp(1.0, W / (2 * math.pi * (TR + Tr)), un[0]), lerp(1.0, H / (2 * math.pi * Tr), un[1])
    sc = lerp(lerp(1.0, 1.52, at(t, s7 + 0.8, 1.6)), 2.25, zoom)
    sc = lerp(sc, 1.0, un[0])
    R = rot3(0.0, pit)
    nu, nv = 96, 48
    ug, vg = np.linspace(0, 1, nu + 1), np.linspace(-0.5, 0.5, nv + 1)
    U, V = np.meshgrid(ug, vg, indexing='ij')
    s_un = sig if un[0] <= 0 else -math.pi
    G = tpoint(U, V, 1 - un[0], 1 - un[1], s_un, sx=sx, sz=sz)
    if grow < 1:                                               # the tube swells out of the circle of the ball
        E = tpoint(U, 0 * V, 1, 1, s_un)
        f0 = BR / (TR + Tr)
        G = lerp(E * f0, G, grow)
    front = tpoint(np.array([0.5]), np.array([0.0]), 1 - un[0], 1 - un[1], -math.pi, sx=sx, sz=sz)[0]
    S = Scene3(R, cx, cy, sc)
    off = np.zeros(3)
    if zoom > 0:                                               # keep the point at infinity in the middle of the left half
        off = -(front @ R.T) * zoom
        off[2] = 0
        S.cx, S.cy = cx + sc * off[0], cy + sc * off[1] - 0.45 * zoom
    if un[0] > 0:
        S.cy = lerp(4.5, 4.5, un[0])
    C = skin_colours(nu, nv)
    S.surface(G[..., 0], G[..., 1], G[..., 2], WHITE, colors=C, ambient=lerp(0.55, 1.0, un[0]), spec=0.16 * (1 - un[0]))
    S.draw(ax, a, zorder=3)

    def path(u, v, col, lw, al, lift=0.012, z=5, dash=None):
        q = S.project(tpoint(u, v, 1 - un[0], 1 - un[1], s_un, lift=lift, sx=sx, sz=sz))
        nr = tpoint(u, v, 1 - un[0], 1 - un[1], s_un, lift=1.0, sx=sx, sz=sz) - tpoint(u, v, 1 - un[0], 1 - un[1], s_un, sx=sx, sz=sz)
        vis = (nr @ R.T)[..., 2] > -0.05
        glow(ax, np.where(vis, q[:, 0], np.nan), np.where(vis, q[:, 1], np.nan), col, al, lw=lw, zorder=z)
        ax.plot(np.where(vis, np.nan, q[:, 0]), np.where(vis, np.nan, q[:, 1]), color=col, lw=lw * 0.7, alpha=0.35 * al, zorder=z - 0.5)
        return q, vis

    w = np.linspace(0, 1, 181)
    ha = a * (1 - at(t, s9 + 1.35, 0.5))
    for lo, hi, col in ((0, 0.5, '#ffd98a'), (0.5, 1, '#d3b6ec')):
        path(np.linspace(lo, hi, 91), np.zeros(91), col, 4.2, ha * (1 - 0.6 * zoom))
    for u0, col, nm in ((0.0, RED, 'Bang'), (0.5, YELLOW, 'infinity')):
        q, vis = path(np.array([u0, u0 + 1e-4]), np.zeros(2), col, 0.1, 0.0)
        glowdot(ax, q[0, 0], q[0, 1], col, ha * (1.0 if vis[0] else 0.35), ms=13 + 5 * zoom, zorder=7)
        g = ha * grow * (1 - zoom) * (1 - at(t, s9 - 0.2, 0.4)) * at(t, s7 + 2.4, 0.6) * (1.0 if vis[0] else 0.0)
        lab(ax, q[0, 0] + max(0.0, 0.9 * math.tanh(q[0, 0] - 9.5)), q[0, 1] - 0.55, nm, g, col, 26)
    # imaginary time: round the tube, in the red of the ring
    ia = ha * at(t, s7 + 1.6, 0.6) * (1 - at(t, B.s(8) + 0.1, 0.7))
    if ia > 0:
        u0 = 0.17 - sig / (2 * math.pi) * 0.0
        u0 = 0.12 if t < c(7, 'So the whole') + 0.2 else 0.12 + 0.30 * at(t, c(7, 'So the whole') + 0.2, 3.0)
        path(np.full(121, u0), np.linspace(-0.5, 0.5, 121), RED, 4.6, ia)
        k = (0.36 * (t - s7 - 1.6) + 0.5) % 1.0 - 0.5
        q, vis = path(np.array([u0, u0]), np.array([k, k + 1e-4]), RED, 0.1, 0.0)
        glowdot(ax, q[0, 0], q[0, 1], WHITE, ia * (1 if vis[0] else 0.4), ms=14, zorder=8)
        lab(ax, 1.0, 7.75, 'imaginary time', ia * at(t, c(7, 'imaginary time') - 0.1, 0.5), RED, 28, ha='left')
    ra = ha * at(t, c(7, 'real time') - 0.2, 0.5) * (1 - at(t, B.s(8), 0.6))
    if ra > 0:
        k = (0.22 * (t - c(7, 'real time'))) % 1.0
        q, vis = path(np.array([k, k + 1e-4]), np.zeros(2), WHITE, 0.1, 0.0)
        glowdot(ax, q[0, 0], q[0, 1], WHITE, ra * (1 if vis[0] else 0.4), ms=14, zorder=8)
        lab(ax, 1.0, 1.25, 'real time', ra, OURS, 28, ha='left')
    lab(ax, 15.4, 8.42, 'the shape is schematic', a * at(t, s7 + 1.9, 0.6) * (1 - at(t, s9 - 0.6, 0.5)), GREY, 20, ha='right')
    if zoom > 0:
        staircase(ax, t, B, S, s_un, a * zoom)


def staircase(ax, t, B, S, sig, a):
    """Round the point at infinity: light's clock closes, the ordinary clock is one imaginary step on after every lap."""
    c = lambda f: cue(B, 8, f)
    t0 = c('Circle') + 0.2
    lap = keyed(t, [(t0, 0.0), (c('comes back') + 0.9, 1.0), (c('The ordinary') + 0.2, 1.0), (c('the same on') - 0.1, 2.0), (c('every lap') + 0.9, 3.0)])
    curl = at(t, c('So its imaginary') - 0.1, 1.5)
    rad, step = 0.34, 0.42
    up = at(t, c('The ordinary') - 0.1, 0.9)
    s = np.linspace(0, max(lap, 1e-3), 400)
    loop = lambda s_, l: S.project(tpoint(0.5 + rad / W1 * np.sin(2 * math.pi * s_), rad / W2 * -np.cos(2 * math.pi * s_), 1, 1, sig, lift=l))
    q0 = loop(s, 0.012)
    glow(ax, q0[:, 0], q0[:, 1], GREEN, a, lw=4, zorder=6)
    # the ordinary clock's imaginary part, drawn as height over the page
    lift_up = step * 2.5
    h = s * lift_up * up
    glow(ax, q0[:, 0], q0[:, 1] + h, RED, a * up * (1 - 0.7 * curl), lw=4.6, zorder=7)
    glowdot(ax, q0[-1, 0], q0[-1, 1], GREEN, a, ms=14, zorder=8)
    if up > 0:
        ax.plot([q0[-1, 0]] * 2, [q0[-1, 1], q0[-1, 1] + h[-1]], color=RED, lw=2, ls=(0, (3, 3)), alpha=0.8 * a * up * (1 - curl), zorder=6.5)
        glowdot(ax, q0[-1, 0], q0[-1, 1] + h[-1], RED, a * up * (1 - 0.7 * curl), ms=14, zorder=8.5)
    # the two clocks
    x, y1, r = 13.45, 6.5, 1.2
    q = np.linspace(0, 2 * math.pi, 120)
    ca = a * at(t, t0 - 0.2, 0.6)
    ax.plot(x + r * np.cos(q), y1 + r * np.sin(q), color=GREEN, lw=3.2, alpha=ca, zorder=5)
    g = math.pi / 2 - 2 * math.pi * lap
    ax.plot([x, x + 0.92 * r * math.cos(g)], [y1, y1 + 0.92 * r * math.sin(g)], color=WHITE, lw=5, alpha=ca, solid_capstyle='round', zorder=6)
    ax.plot([x, x], [y1 + r, y1 + r + 0.2], color=GREEN, lw=4, alpha=ca)
    lab(ax, x, y1 - r - 0.42, "light's clock", ca, GREEN, 26)
    # the ordinary clock, its imaginary direction as a ladder of equal steps; then the ladder is seen to be a ring
    cb = ca * up
    n = 3
    hh = 0.72
    yb = 1.55
    if cb > 0:
        kap = 2 * math.pi / hh * curl                            # bent until one step is once round: the step is the ring's length
        mag = 1 + 5.2 * curl ** 5
        px, py = x - (mag / kap) * curl ** 2 if kap > 0 else x, lerp(yb, yb + 1.12, curl)

        def bent(l):
            l = np.asarray(l, float) * hh
            if kap < 1e-6:
                return px + 0 * l, py + mag * l
            return px + mag * (1 - np.cos(kap * l)) / kap, py + mag * np.sin(kap * l) / kap

        X, Y = bent(np.linspace(0, lerp(n, 1.0, curl), 240))
        glow(ax, X, Y, RED, cb, lw=3.8, zorder=5)
        for j in range(n + 1):
            X, Y = bent(j)
            ax.plot([X - 0.24, X + 0.24], [Y] * 2, color=RED, lw=3.4, alpha=cb * (1 - curl), zorder=5.5)
        X, Y = bent(min(lap, n) if curl <= 0 else lap + 0.45 * (t - c('So its imaginary')) if curl > 0.95 else min(lap, n))
        glowdot(ax, float(X), float(Y), WHITE, cb, ms=14, zorder=8)
        lab(ax, x + 0.6, yb + hh * 1.5, 'the same\nstep', cb * at(t, c('the same on') - 0.2, 0.5) * (1 - min(1.0, 4 * curl)), RED, 24, ha='left')
        lab(ax, x, 0.98, 'the ordinary clock', cb, RED, 26)
    lab(ax, x, 3.95, 'Gibbons, Hawking, 1977', a * at(t, c('and even empty') - 0.1, 0.5), WHITE, 22)
    lab(ax, x, yb + 1.12, 'warm', a * at(t, c('is warm') - 0.35, 0.5), RED, 30)


SP = 1.22                                                      # one unit of light's clock on the page of the plane
CENTRE = (W1 / 2, 0.0)


@lru_cache(maxsize=1)
def plane_images():
    """The size over the whole page, as colours: with its two signs, and with the sign forgotten."""
    nx, ny = 800, 450 + 1
    x = CENTRE[0] + (np.linspace(0, 16, nx) - 8.0) / SP
    y = np.linspace(-1.0, 10.0, 551) - 4.5
    X, Y = np.meshgrid(x, y / SP)
    z = size(X, Y)
    z = np.where(np.isfinite(z), z, 1e6)
    return paint(z), paint(z, 1.0)


def plane(fig, t, B):
    s9 = B.s(9)
    a = at(t, s9 + 1.6, 0.5) * (1 - at(t, B.s(10) + 0.05, 0.9))
    if a <= 0:
        return
    c = lambda f: cue(B, 9, f)
    ax = cam(fig, zorder=2)
    W, H = SP * W1, SP * W2
    glue = at(t, c('So glue') + 0.1, 1.3)
    I0, I1 = plane_images()
    I = I0 if glue <= 0 else I1 if glue >= 1 else lerp(I0, I1, glue)
    # the tile opens to the whole plane
    op = at(t, s9 + 1.95, 0.9)
    x0, x1, y0, y1 = lerp(8 - W / 2, 0, op), lerp(8 + W / 2, 16, op), lerp(4.5 - H / 2, 0, op), lerp(4.5 + H / 2, 9, op)
    dim = lerp(1.0, 0.72, op)
    im = ax.imshow(I, extent=(0, 16, -1, 10), origin='lower', interpolation='bilinear', alpha=a * dim, zorder=1, aspect='auto')
    im.set_clip_path(mp.Rectangle((x0, y0), x1 - x0, y1 - y0, transform=ax.transData))
    bx = lambda i, j: (8 + W * (i - 0.5), 4.5 + H * j)          # our Bangs
    la = a * at(t, s9 + 2.2, 0.6)
    for i in range(-2, 5):
        ax.plot([bx(i, 0)[0]] * 2, [0, 9], color=WHITE, lw=1.6, alpha=0.55 * la, zorder=3)
    for j in range(-2, 3):
        ax.plot([0, 16], [bx(0, j)[1]] * 2, color=WHITE, lw=1.6, alpha=0.55 * la, zorder=3)
    # the slide: one cell, half way across and half way up
    s1, s2 = at(t, c('half way across') - 0.15, 0.95), at(t, c('and half way up') - 0.05, 0.95)
    sa = a * at(t, c('To change') - 0.1, 0.5) * (1 - at(t, c('So glue') + 0.2, 0.7))
    if sa > 0:
        dx, dy = W / 2 * s1, H / 2 * s2
        ex = (0 + dx, 16 + dx, -1 + dy, 10 + dy)
        im2 = ax.imshow(I0, extent=ex, origin='lower', interpolation='bilinear', alpha=sa, zorder=4, aspect='auto')
        p = bx(0, -0.5)
        im2.set_clip_path(mp.Rectangle((p[0] + dx, p[1] + dy), W, H, transform=ax.transData))
        ax.add_patch(mp.Rectangle((p[0] + dx, p[1] + dy), W, H, fc='none', ec=YELLOW, lw=5, alpha=sa, zorder=5))
        for i, j in ((0, 0), (1, 0)):
            q = bx(i, j)
            glowdot(ax, q[0] + dx, q[1] + dy, '#ffe2a0', sa, ms=13, zorder=6)
        q = bx(0, 0)
        k = min(1.0, 0.5 * s1 + 0.5 * s2)
        if k > 0.02:
            ax.plot([q[0], q[0] + dx, q[0] + dx], [q[1], q[1], q[1] + dy], color=YELLOW, lw=3.4, ls=(0, (4, 3)), alpha=sa, zorder=5.5)
    # the Bangs: ours, and the mirror's in the middle of the cells
    mid = at(t, c('gets a new') - 0.2, 0.3)
    for i in range(-2, 5):
        for j in range(-2, 4):
            q = bx(i, j)
            beat_ = math.sin(math.pi * float(np.clip((t - c('Our grid') + 0.1 - 0.05 * (i + j)) / 0.9, 0, 1)))
            glowdot(ax, q[0], q[1], WHITE if glue > 0.5 else '#ffe2a0', la, ms=13 + 9 * beat_, r=2, zorder=7)
            q = bx(i + 0.5, j + 0.5)
            d = math.hypot(q[0] - 8, q[1] - 4.5) / 9
            n = at(t, c('gets a new') - 0.1 + 1.7 * d, 0.35)
            pre = la * (1 - n)
            ax.plot([q[0]], [q[1]], 'o', ms=12, mfc='none', mec='#e3cdf5', mew=2.4, alpha=pre, zorder=7)
            glowdot(ax, q[0], q[1], WHITE, la * n, ms=13 + 12 * n * (1 - n) * 2, r=2, zorder=7)
            for w0 in (0.0, 0.8):                              # here the mirror's Bangs were
                w = (t - c("where the mirror's") + 0.1 - w0) / 1.3
                if 0 < w < 1:
                    ax.plot([q[0]], [q[1]], 'o', ms=14 + 46 * w, mfc='none', mec='#cfa9ea', mew=3.0, alpha=la * (1 - w), zorder=6.8)
    if mid > 0:
        # the new cells: the lines through the old points and the new
        g = a * at(t, c('That') - 0.7, 0.8)
        for i in range(-3, 6):
            for sg in (1, -1):
                p = bx(i, -3 * sg), bx(i + 6, 3 * sg)
                ax.plot([p[0][0], p[1][0]], [p[0][1], p[1][1]], color=GREEN, lw=2.4, alpha=0.75 * g, zorder=4.5)
    pt = a * at(t, c('one step') - 0.2, 0.5)
    if pt > 0:
        ax.add_patch(mp.FancyBboxPatch((4.35, 0.98), 7.3, 0.66, boxstyle='round,pad=0.12', fc=BG, ec='none', alpha=0.88 * pt, zorder=8.5))
        lab(ax, 8.0, 1.31, 'one step at the prime two', pt, WHITE, 32, z=9)


# ====================================================================================================== beat 10: back to the line

def last(fig, t, B):
    s = B.s(10)
    a = at(t, s - 0.1, 0.9)
    if a <= 0:
        return
    c = lambda f: cue(B, 10, f)
    fin = at(t, c('So where') - 0.35, 1.9)                      # the upper crossing comes to its place in the shared picture
    ux = XB + SA * KUS / 2
    k = lerp(1.0, 3.4 / (SA * 0.8), fin)
    PX = lambda x: lerp(0, 1, 1) * (8.0 + (x - lerp(8.0, ux, fin)) * k)
    PY = lambda y: lerp(Y0, 1.7, fin) + (y - Y0) * k
    ax = cam(fig, zorder=1)
    # the sizes with their sign: fold the mirror half over onto ours
    fold = at(t, c('are the same') - 0.75, 1.5)
    sq = at(t, c('The size, squared') + 0.0, 1.0)
    th = math.pi * (1 - fold)
    ax.plot([0, 16] if fin > 0 else [PX(XB), PX(16)], [PY(Y0)] * 2, color=GREY, lw=2.0, alpha=0.8 * a, zorder=2)
    if sq < 1:
        L = 10.2
        ax.plot([XB, XB + L], [Y0, Y0], color=OURS, lw=6, alpha=a * (1 - sq), zorder=3, solid_capstyle='round')
        Lm = lerp(XB + 0.4, L, fold)
        ax.plot([XB, XB + Lm * math.cos(th)], [Y0, Y0 + Lm * math.sin(th)], color=MIRROR, lw=6, alpha=a * (1 - sq), zorder=3.2, solid_capstyle='round')
    bd = a * (1 - at(t, c('And our side') - 0.3, 0.6))
    if bd > 0:                                                 # three sizes and their mirrors; together they go to their squares
        for j in (0.55, 1.1, 1.65):
            for col, w in ((OURS, 0.0), (MIRROR, th)):
                d = SA * lerp(j, j * j, sq)
                glowdot(ax, XB + d * math.cos(w), Y0 + d * math.sin(w), mix(col, WHITE, sq), bd, ms=13, r=2, zorder=5)
        glowdot(ax, XB, Y0, RED, bd, ms=14, zorder=6)
    lab(ax, 14.0, Y0 + 0.42, 'size, squared', a * at(t, c('The size, squared') + 0.2, 0.5) * (1 - at(t, c('They have') - 0.2, 0.5)), WHITE, 24)
    # our curve, clear of the line
    cu = a * at(t, c('the line we') - 0.2, 0.8) * (1 - at(t, c('So where') - 0.3, 0.9))
    if cu > 0:
        A = np.linspace(0, 4.2, 500)
        y = YL(A, KUS)
        m = y < 8.4
        dr = at(t, c('the line we') - 0.2, 1.3)
        n = max(2, int(m.sum() * dr))
        glow(ax, PX(XL(A)[m][:n]), PY(y[m][:n]), WHITE, cu, lw=3.0, zorder=3)
        # looked for all along the line, and not found
        v = (t - c('has no crossings') + 0.15) / 1.5
        if 0 < v < 1:
            q = 2.6 * v
            ax.plot([XL(q)] * 2, [Y0, float(YL(q, KUS))], color=RED, lw=5, alpha=cu, zorder=4)
            glowdot(ax, float(XL(q)), Y0, RED, cu, ms=13, zorder=6)
    # the crossings: from the touching point round the circle of size one, one up and one down
    g = at(t, c('They have') - 0.1, 0.4)
    if g > 0:
        w = math.acos(KUS / 2) * at(t, c('stepped off') - 0.1, 1.9)
        q = np.linspace(0, max(w, 1e-3), 60)
        ci = a * (1 - at(t, c('So where') - 0.2, 0.8))
        for sg, col in ((1, GOLD), (-1, BLUE)):
            ax.plot(PX(XB + SA * np.cos(q)), PY(Y0 + sg * SA * np.sin(q)), color=col, lw=2.6, ls=(0, (4, 4)), alpha=0.8 * g * ci, zorder=4)
            glowdot(ax, PX(XB + SA * math.cos(w)), PY(Y0 + sg * SA * math.sin(w)), col, g, ms=15, zorder=7)
        x = PX(XB + SA * math.cos(w))
        ax.plot([x, x], [PY(Y0), PY(Y0 + SA * math.sin(w))], color=DIM, lw=1.6, ls=(0, (4, 4)), alpha=g, zorder=3)
        lab(ax, x + 0.6, PY(Y0 + SA * math.sin(w)) + 0.05, 'one up', ci * at(t, c('one up') - 0.15, 0.4), GOLD, 28, ha='left')
        lab(ax, x + 0.6, PY(Y0 - SA * math.sin(w)) + 0.05, 'one down', ci * at(t, c('one down') - 0.15, 0.4), BLUE, 28, ha='left')


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    if t >= B.e(10) - 0.35:                                    # the join: exactly the shared picture
        lifted(cam(fig))
        return
    the_line(fig, t, B)
    clocks(fig, t, B)
    ball(fig, t, B)
    torus(fig, t, B)
    plane(fig, t, B)
    last(fig, t, B)
