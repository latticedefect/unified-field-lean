"""The step's number and its two roots. The number is what a count misses by. Put in the middle of a quadratic whose last coefficient is
the prime, it is the sum of two roots whose product is the prime: half the way round a rectangle of fixed area. The square is the
tightest rectangle, so below that much fence the roots leave the real line, and the area that is missing is a square too. Two squares that
always add up to the prime are the legs of a right triangle with a fixed long side: a circle. The viewer should leave knowing why there is
an edge, why past it there is a circle, and why the circle sits at one half.

Claims:
- y^2 = x^3 - x has eight points modulo five (seven and one at infinity), so its number is 5 + 1 - 8 = -2 -> counted by the code (POINTS5);
  Vendor/Whole/Dec25/GaussianFrobenius/FrobeniusSign.lean: trace_zmod (2A with 5 = A^2 + B^2, A odd, 2A = 6 mod 8: A = -1)
- whatever the number, the roots add to it and multiply to the prime -> algebra (x^2 - ax + p); inside the circle also Vendor/Whole/Nov21/GeometricClock/GeometricClock.lean: satA_add_satB, satA_mul_satB
- a rectangle of area p needs at least 2 sqrt p of fence for half its way round, and the square is the only one that does with that ->
  classical (the inequality of the means); the shortfall p - (a/2)^2 is the square of the imaginary part -> satA's definition, same file
- with a^2 <= 4p both roots have length sqrt p -> GeometricClock.lean: ramanujan_on_circle; Theorems/Thm_RH_EsTower_ihara_root_on_circle.lean
- a quarter of the number's square plus the other square is the prime, in whole numbers, for this curve at p = 1 mod 4 ->
  Vendor/Whole/Dec25/GaussianFrobenius/GaussianFrobenius.lean: trace_sq_add_sq, exists_gaussian_frobenius
- at five the root is -1 + 2i, a corner of the gold square of the last section; it generates the same gold grid, being i (2 + i), and gives the same turned
  grid, its turn being minus the old one ((-1 + 2i)/(-1 - 2i) = -(2 + i)/(2 - i), which carries the lower root onto the upper: drawn) -> computed; exists_gaussian_frobenius, frobenius_in_rung_one, two_sq_unique (FrobeniusSign.lean)
- for this curve every root is a grid point (p = 1 mod 4) or sits straight above zero (p = 3 mod 4) -> exists_gaussian_frobenius,
  trace_eq_zero_of_mod_four; the dots are point counts done by the code
- for every elliptic curve at every good prime the roots are on the circle (Hasse) -> Vendor/Whole/Dec14/FreyStitch/SpinCircle.lean:
  spin_circle, hasse_bound; the crowd is y^2 = x^3 - x and y^2 + y = x^3 - x, counted by the code
- as powers of the prime the two lengths are s and 1 - s; the circle is s = 1/2 -> Vendor/Whole/Nov16/LightCone.lean:
  re_half_iff_confined, lam_real_eq_cosh; Vendor/Whole/Nov16/TouchStep.lean: fugacity_on_circle_iff
- the far end of the dial, p + 1, has roots p and 1: exponents one and zero -> Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean: vacuum_eq
- the bound is Ramanujan's; it is a theorem for curves, and is not known for every wave -> hasse_bound; open: RamanujanPetersson
  (dag/plans/2026-12-25_big_picture.md 10.12)
- the horizon of a spinning hole obeys the same quadratic -> next section (Theorems/Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan.lean)
Changed from the last cut: (27 December) a breath after the lines that carry the chapter; words and pictures as they were.
Refined (2026-12-26): every picture is timed on its word; the empty box p3_object leaves is filled by the count (6 - 8 = -2) and moves into the
quadratic; the 25 places are tried one by one; the two sides come off the rectangle and lie down as the fence; the picture tips as the roots part;
the turned lattice is drawn, not said; the pair a bigger miss would tear apart is shown and taken back. Voice: "always" became "whatever the
number", since the number runs while it is said; "Last step" is gone.
Changed from the cut before: the dial had no origin and the circle no reason; now the number is counted on a real curve, the edge is the
square, and the circle is Pythagoras. "Every change at a prime" sliding onto a point is replaced by all the primes of a real curve.
"""
import cmath
from kit import *
from engine import cue as word_at

TITLE = 'One quadratic, and its edge'
BEATS = [
    "Where does a step's number come from? From counting. Take a curve, and look for its points in a tiny world of numbers that wraps around after five.",
    "You'd expect about as many points as the prime. The count misses by a little, and that miss is the number.",
    ("Put it in the middle of a quadratic, with the prime at the end. Whatever the number, the two roots multiply to the prime. So picture a rectangle with that area, whose sides are the roots.", 0.6),
    "The middle number is the two sides added up: the fence for half the way round. Turn it down like a dial, and the rectangle has to get squarer.",
    "The square is as tight as it gets. There, the two roots collide. Give it any less fence, and it can't hold the area.",
    ("But look at what's missing. It's a square too, and its side is how far the roots step off the real line: one up, one down. Turn the picture, and there's a ring we were seeing edge-on.", 1.2),
    ("Two squares that always add up to the prime. That's Pythagoras, with a long side that never changes. So the roots are stuck on a circle.", 0.8),
    "Set the dial to our curve's number, and the root lands on a grid point. It's another corner of the gold square, and it makes the same turned lattice.",
    ("Now do it at every prime, and shrink all the circles to one size. A bigger miss would tear a pair apart, one inside, one outside. For curves that never happens. It's a theorem.", 0.6),
    ("Measure lengths as powers of the prime. The two powers always add to one, so swapping the roots is a flip about one half. The circle is that mirror.", 0.8),
    "That edge is Ramanujan's bound. Much of what follows is another way of looking at this one picture, starting with a black hole.",
]

def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


P = 5.0
SQ = math.sqrt(P)
EDGE = 2 * SQ
POINTS5 = [(x, y) for x in range(5) for y in range(5) if (y * y - x ** 3 + x) % 5 == 0]
COUNT = P + 1 - (len(POINTS5) + 1)                        # the curve's number at five: -2
PIC = (4.2, 4.55)                                         # the centre of the last picture
MID = 10.1                                                # where the circle stands beside the formula


# ------------------------------------------------------------------------------------------------------------- counted data

def traces(f, pmax, bad=()):
    """(p, p + 1 - #E(F_p)) for v^2 = f(x), by summing the quadratic character."""
    out = []
    for p in primes_upto(pmax):
        p = int(p)
        if p == 2 or p in bad:
            continue
        chi = np.full(p, -1)
        chi[np.arange(p, dtype=np.int64) ** 2 % p] = 1
        chi[0] = 0
        out.append((p, -int(chi[f(np.arange(p, dtype=np.int64), p)].sum())))
    return np.array(out)


def prepare(work):
    path = data_path(work, 'p3_quadratic.npz')
    if os.path.exists(path):
        return
    cube = lambda x, p: x * x % p * x % p
    np.savez(path, cm=traces(lambda x, p: (cube(x, p) - x) % p, 560), gen=traces(lambda x, p: (4 * cube(x, p) - 4 * x + 1) % p, 2600, bad=(37,)))


@lru_cache(maxsize=None)
def data():
    d = np.load(data_path(workdir(), 'p3_quadratic.npz'))
    return d['cm'], d['gen']


# ------------------------------------------------------------------------------------------------------------- small pieces

def shaded(ax, x, y, r, col, a, label=None, z=5, fs=20):
    if a <= 0:
        return
    for k in range(12):
        f = k / 11
        ax.add_patch(mp.Circle((x - 0.24 * r * f, y + 0.26 * r * f), r * (1 - 0.72 * f), color=mix(mix(col, BG, 0.30), mix(col, WHITE, 0.45), f),
                               alpha=a if k == 0 else a * 0.30, lw=0, zorder=z + 0.01 * k))
    if label:
        ax.text(x, y - 0.01, label, fontsize=fs, color=BG, ha='center', va='center', alpha=a, zorder=z + 0.1, fontweight='bold')


def dial(ax, x, y, r, lam, a):
    """The dial: its yellow stretch is where the roots are on the circle."""
    if a <= 0:
        return
    ang = lambda v: math.radians(90 - v / 7.0 * 135)
    ax.add_patch(mp.Circle((x, y), r, fc='#161b26', ec=GREY, lw=2, alpha=a, zorder=4))
    for v0, v1, c, w in ((-7, 7, DIM, 3), (-EDGE, EDGE, YELLOW, 5)):
        v = np.linspace(v0, v1, 60)
        ax.plot(x + 0.84 * r * np.cos([ang(q) for q in v]), y + 0.84 * r * np.sin([ang(q) for q in v]), color=c, lw=w, alpha=a, zorder=4.1, solid_capstyle='butt')
    ax.plot([x, x + 0.68 * r * math.cos(ang(lam))], [y, y + 0.68 * r * math.sin(ang(lam))], color=WHITE, lw=4, alpha=a, zorder=4.2, solid_capstyle='round')
    ax.plot([x], [y], 'o', ms=9, color=WHITE, alpha=a, zorder=4.3)


BOX = (14.1, 7.35, 1.5)                                   # where the empty box waits while the points are counted


def number_box(ax, x, y, w, h, s, size, a, pulse=0.0):
    if a <= 0:
        return
    ax.add_patch(mp.FancyBboxPatch((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0,rounding_size=0.15', fc='#1b2030', ec=YELLOW, lw=1.8 + 2.6 * pulse, alpha=a, zorder=5.9))
    ax.text(x, y - 0.01, s, fontsize=size, color=YELLOW, alpha=a, ha='center', va='center', zorder=6)


def waiting_box(ax, t, B):
    """The question mark the last section handed over; the count fills it, and it moves into the quadratic."""
    if t >= B.s(2) + 1.25:
        return
    go, into = at(t, 0.5, 1.6), at(t, B.s(2) - 0.05, 1.3)
    full = at(t, B.e(1) - 0.25, 0.4)
    x, y = lerp(lerp(8.0, BOX[0], go), 4.35 + 1.79 * 64 / 34, into), lerp(lerp(4.5, BOX[1], go), 6.15, into)
    w = lerp(2.0, BOX[2], go)
    beat_ = 0.5 + 0.5 * math.cos(3.2 * t)
    k = 64 / 34
    number_box(ax, x, y, lerp(w, 1.02 * k, into), lerp(w, 0.74 * k, into), ('?' if t < B.e(1) - 0.35 else '') if full < 0.5 else '−2', lerp(62, 46, go) if full < 0.5 else lerp(46, 50, into),
               (0.6 + 0.4 * beat_) if full < 0.5 else 1.0, beat_ * (1 - into) + 1.5 * math.exp(-((t - B.e(1) - 0.05) / 0.25) ** 2))


def quadratic(ax, x, y, lam, a, size=34, box=0.0, back=0.0, own=1.0):
    """x^2 - lam x + 5, each piece in a fixed place so nothing jumps while the number runs."""
    if a <= 0:
        return
    s = size / 34
    if back > 0:
        ax.add_patch(mp.FancyBboxPatch((x - 0.3, y - 0.42), 4.45, 0.84, boxstyle='round,pad=0,rounding_size=0.2', fc=BG, ec='none', alpha=0.9 * a * back, zorder=3.6))
    for dx, lab, col in ((0, r'$x^2$', WHITE), (0.92, r'$-$', WHITE), (2.62, r'$x$', WHITE), (3.22, r'$+$', WHITE), (3.88, r'$5$', WHITE)):
        ax.text(x + dx * s, y, lab, fontsize=size, color=col, alpha=a, ha='center', va='center', zorder=5)
    if own > 0:
        number_box(ax, x + 1.79 * s, y, 1.02 * s, 0.74 * s, f'{lam:.1f}'.replace('-', '−'), size * 0.8, a if own >= 1 else 1.0, box)


def lam_at(t, B):
    """The setting of the dial through the section."""
    c = lambda i, f: cue(B, i, f)
    keys = [(c(2, 'Whatever'), COUNT), (c(2, 'So picture') - 0.2, 6.0), (c(2, 'whose sides') - 0.3, 6.0), (c(2, 'whose sides') + 0.9, 4.9), (B.e(2) - 0.1, 6.0),
            (c(3, 'Turn it down') + 0.1, 6.0), (B.e(3) + 0.1, 4.85), (c(4, 'There, the') + 0.3, EDGE), (c(4, 'Give it any') + 0.1, EDGE), (c(4, "it can't") + 0.9, 3.5),
            (c(5, 'its side') + 0.1, 3.2), (c(5, 'one up'), 1.7), (c(5, 'Turn the picture'), 2.0), (B.e(5) - 0.5, 2.9), (B.s(6) + 1.0, 2.6), (B.s(6) + 3.4, 3.9), (B.e(6) - 0.6, -3.4),
            (B.s(7) + 0.4, -3.4), (c(7, 'lands on') + 0.3, COUNT)]
    return keyed(t, keys)


# -------------------------------------------------------------------------------------------------- the tiny world, rolled up

def torus_tiles(roll, bend, spin, cx, cy, sc, looked=25.0):
    """The 5 x 5 table of residues, first flat, then rolled into a tube, then bent into a ring; the curve's points are gold tiles.
    `looked`: how many of the 25 have been tried so far, row by row from the bottom."""
    m = 12
    cuts = np.concatenate([[0], np.linspace(0.05, 1.0, m)[:-1]])
    g = np.concatenate([k + cuts for k in range(5)] + [[5.0]]) / 5
    uu, vv = np.meshgrid(g, g, indexing='ij')               # u: the residue x, v: the residue y
    a, b = (uu - 0.5) * 2 * math.pi, (vv - 0.5) * 2 * math.pi
    s, q = max(1e-3, roll), max(1e-3, bend)
    Y, Z = np.sin(s * b) / s, (np.cos(s * b) - 1) / s + roll  # the table curls away from the eye; the tube's axis is at depth 0
    R = 2.05 / q
    ang = a * q * (2 * math.pi) / (2 * math.pi) + spin * bend
    X = lerp(a, (R + Y) * np.sin(ang), min(1.0, 40 * bend))
    Yb = lerp(Y, (R + Y) * np.cos(ang) - R + 2.05 * bend, min(1.0, 40 * bend))
    k = np.arange(len(g) - 1)
    edge = (k % (m) == 0)
    tile_of = np.minimum(k // m, 4)
    dark, tile, gold, hot = rgb('#0f131c'), rgb('#3f4c6b'), rgb(GOLD), rgb('#8fa3cf')
    cols = np.empty((len(k), len(k), 3))
    for i in k:
        for j in k:
            n = 5 * tile_of[j] + tile_of[i]
            cols[i, j] = dark if edge[i] or edge[j] else hot if 0 <= looked - n < 1 and looked < 25 else gold if n < looked and (tile_of[i], tile_of[j]) in POINTS5 else tile
    S = Scene3(rot3(0.0, -0.95 * bend - 0.25 * roll * (1 - bend)), cx, cy, sc)
    S.surface(X, Yb, Z, WHITE, colors=cols, spec=0.22, ambient=0.45)
    return S


def scene_count(ax, t, B):
    """Beats 0 and 1: the curve, its points in the world of five, and the miss."""
    a = 1 - B.q(2, -0.15, 0.65)
    if a <= 0:
        return
    look, wrap = cue(B, 0, 'and look for') + 0.1, cue(B, 0, 'that wraps') - 0.1
    # the curve over the real numbers
    ar = B.q(0, 0.2, 0.6) * (1 - at(t, look - 0.1, 0.5))
    if ar > 0:
        f = ease((t - B.s(0) - 0.6) / (look - B.s(0) - 0.7))
        k = 1.55
        x1 = np.linspace(-1, 0, 200)
        y1 = np.sqrt(np.clip(x1 ** 3 - x1, 0, None))
        x2 = np.linspace(1, 2.35, 200)
        y2 = np.sqrt(np.clip(x2 ** 3 - x2, 0, None))
        ax.plot([1.5, 13.0], [4.4, 4.4], color=DIM, lw=1.4, alpha=ar)
        ax.plot([7.6, 7.6], [1.1, 7.7], color=DIM, lw=1.4, alpha=ar)
        for X, Y in ((np.concatenate([x1, x1[::-1]]), np.concatenate([y1, -y1[::-1]])), (np.concatenate([x2[::-1], x2]), np.concatenate([y2[::-1], -y2]))):
            px, py = partial(7.6 + 2.2 * X, 4.4 + k * Y * 0.78, f)
            if f > 0:
                glow(ax, px, py, GOLD, ar, lw=4)
                glowdot(ax, px[-1], py[-1], GOLD, ar, ms=13)
        txt(ax, 4.0, 6.7, r'$y^2=x^3-x$', ar * at(t, cue(B, 0, 'Take a curve') - 0.4, 0.6), size=36, color=GOLD, ha='center')
    # the table of five by five, then rolled up
    ta = at(t, look + 0.2, 0.6) * a
    if ta > 0:
        roll, bend = at(t, wrap, 1.2), at(t, wrap + 1.0, 1.6)
        cx = lerp(8, 4.6, B.q(1, -0.4, 1.4))
        cy = lerp(4.4, 4.45, bend)
        S = torus_tiles(roll, bend, 0.55 * max(0.0, t - wrap - 1.0), cx, cy, lerp(0.90, 1.05, bend), looked=25.0 * (t - look - 0.4) / max(0.6, wrap - look - 0.5))
        S.draw(ax, a=ta)
        flat = ta * (1 - at(t, wrap - 0.3, 0.4))
        for k in range(5):
            c = (k + 0.5 - 2.5) * 0.90 * 2 * math.pi / 5
            txt(ax, 8 + c, 4.4 - 0.90 * math.pi - 0.36, str(k), flat, size=24, color=GREY, ha='center', slide=0)
            txt(ax, 8 - 0.90 * math.pi - 0.36, 4.4 + c, str(k), flat, size=24, color=GREY, ha='center', slide=0)
    if B.on(1):
        n = len(POINTS5) + 1
        txt(ax, 4.6, 1.05, 'the points modulo five', B.q(1, 0.6, 0.8) * a, size=22, color=GREY, ha='center')
        xs = [8.85 + 0.90 * k for k in range(n)]
        for k in range(int(P) + 1):
            f = B.q(1, 0.7 + 0.1 * k, 0.5) * a
            ax.add_patch(mp.Circle((xs[k], 4.75), 0.40, fill=False, ec=GREY, lw=2, alpha=f))
        txt(ax, (xs[0] + xs[5]) / 2, 5.65, 'expected: 5, and one at infinity', B.q(1, 1.0, 0.7) * a, size=24, color=GREY, ha='center')
        tb, tm = cue(B, 1, 'The count') - 0.5, cue(B, 1, 'and that miss') - 0.1
        for k in range(n):
            f = at(t, tb + 0.17 * k, 0.55)
            if f > 0:
                extra = k > P
                sx, sy = 4.6 + 1.9 * math.cos(2.4 * k), 4.45 + 1.1 * math.sin(2.4 * k)
                pop = 1 + 0.25 * extra * math.exp(-((t - tm + 0.5) / 0.25) ** 2)
                shaded(ax, lerp(sx, xs[k], f), lerp(sy, 4.75, f) + 0.9 * math.sin(math.pi * f), 0.33 * pop, YELLOW if extra else GOLD, a * min(1, 3 * f),
                       '∞' if k == int(P) else None, fs=24)
        # expected less found is the number, and it goes into the waiting box
        for k, (s_, c_, x_) in enumerate((('6', GREY, 10.6), ('−', WHITE, 11.2), ('8', GOLD, 11.8), ('=', WHITE, 12.45))):
            txt(ax, x_, 3.35, s_, at(t, tm + 0.12 * k, 0.4) * a, size=44, color=c_, ha='center')
        q = at(t, tm + 0.55, 0.4)
        fl = at(t, B.e(1) - 0.75, 0.75)
        if q > 0 and fl < 1:
            txt(ax, lerp(13.3, BOX[0], fl), lerp(3.35, BOX[1], fl), '−2', q, size=46, color=YELLOW, ha='center', slide=0, zorder=7)


# ------------------------------------------------------------------------------------------------- the fence and the squares

def scene_fence(ax, t, B, lam):
    a = B.q(2, 0.6, 0.8) * (1 - B.q(6, -1.0, 0.8))
    if a <= 0:
        return
    al, be = roots(lam)
    mv = B.q(3, -0.4, 1.2)
    U, x0, y0 = lerp(1.7, 1.1, mv), lerp(3.75, 0.95, mv), lerp(2.35, 2.95, mv)
    ar = at(t, cue(B, 2, 'So picture') - 0.1, 0.8) * a
    if ar > 0:
        real = lam >= EDGE - 1e-6
        A, Bb = (al.real, be.real) if real else (lam / 2, lam / 2)
        if not real:                                        # the area it should hold, and what is missing
            gap = P - lam * lam / 4
            side = math.sqrt(gap)
            m = at(t, cue(B, 5, "It's a square") - 0.2, 1.6)                            # the missing corner melts into a square
            g = ar * (1 - m)
            if g > 0:
                L, S = SQ * U, lam / 2 * U
                ax.add_patch(mp.Polygon([(x0 + S, y0), (x0 + L, y0), (x0 + L, y0 + L), (x0, y0 + L), (x0, y0 + S), (x0 + S, y0 + S)], closed=True, fc=RED,
                                        ec=RED, lw=1.6, alpha=(0.55 + 0.3 * math.sin(5 * (t - B.s(5))) * B.q(5, 0.0, 0.3)) * g))
            if m > 0:
                s2 = side * U
                xs, ys = lerp(x0 + lam / 2 * U, x0 + lam / 2 * U + 0.55, m), y0
                ax.add_patch(mp.Rectangle((xs, ys), s2, s2, fc=RED, ec=RED, lw=2, alpha=0.55 * ar * m))
                txt(ax, xs - 0.28, y0 + 0.5, '+', ar * m, size=30, ha='center', slide=0)
                txt(ax, xs + s2 + 0.32, y0 + 0.5, '= 5', ar * m, size=28, slide=0)
        ax.add_patch(mp.Rectangle((x0, y0), A * U, Bb * U, fc='#2b3350', ec='none', alpha=ar))
        ax.plot([x0, x0, x0 + A * U, x0 + A * U], [y0, y0 + Bb * U, y0 + Bb * U, y0], color=DIM, lw=1.6, alpha=ar)
        ax.plot([x0, x0 + A * U], [y0, y0], color=GOLD, lw=6, alpha=ar, solid_capstyle='butt', zorder=4)
        ax.plot([x0, x0], [y0, y0 + Bb * U], color=BLUE, lw=6, alpha=ar, solid_capstyle='butt', zorder=4)
        if real:
            txt(ax, x0 + A * U / 2, y0 + Bb * U / 2, 'area 5', ar * (1 - B.q(4, 2.6, 0.6)), size=24, ha='center', slide=0)
        sd = at(t, cue(B, 2, 'whose sides') - 0.3, 0.5) * ar * (1 - at(t, cue(B, 3, 'two sides') - 0.3, 0.5))
        txt(ax, x0 + A * U / 2, y0 - 0.45, f'{A:.1f}', sd, size=30, color=GOLD, ha='center', slide=0)
        txt(ax, x0 - 0.52, y0 + Bb * U / 2, f'{Bb:.1f}', sd, size=30, color=BLUE, ha='center', slide=0)
        # the fence: the two sides come off the rectangle and lie down in one line
        f = at(t, cue(B, 3, 'two sides') - 0.2, 0.3) * a * (1 - B.q(5, 0.0, 0.8))
        if f > 0:
            yb = 1.95
            v = at(t, cue(B, 3, 'two sides') - 0.1, 1.5)
            ax.plot([x0, x0 + A * U], [lerp(y0, yb, v)] * 2, color=GOLD, lw=10, alpha=f, solid_capstyle='butt', zorder=4)
            an, bx, by = math.pi / 2 * (1 - v), lerp(x0, x0 + A * U, v), lerp(y0, yb, v)
            ax.plot([bx, bx + Bb * U * math.cos(an)], [by, by + Bb * U * math.sin(an)], color=BLUE, lw=10, alpha=f, solid_capstyle='butt', zorder=4)
            ed = at(t, cue(B, 4, 'The square is') + 0.3, 0.6) * f
            ax.plot([x0 + EDGE * U] * 2, [yb - 0.35, yb + 0.35], color=YELLOW, lw=3, alpha=ed, zorder=5)
            txt(ax, x0 + EDGE * U, yb - 0.72, 'the least that will do', ed, size=23, color=YELLOW, ha='center', slide=0)
            fw = at(t, cue(B, 3, 'the fence') - 0.1, 0.5) * f
            txt(ax, x0, yb - 0.66, 'fence', fw * (1 - ed), size=26, color=GREY, slide=0)
            txt(ax, x0 + 1.35, yb - 0.66, f'{A + Bb:.1f}', fw * (1 - ed), size=28, color=YELLOW, slide=0)
        hit = math.exp(-((t - cue(B, 4, 'There, the') - 0.35) / 0.35) ** 2) if B.on(4) else 0
        if hit > 0.02:
            ax.add_patch(mp.Rectangle((x0 - 0.12, y0 - 0.12), SQ * U + 0.24, SQ * U + 0.24, fill=False, ec=YELLOW, lw=5, alpha=hit))


def view(u):
    """From the page (dial to the right, root upward) to looking down the dial (real part right, imaginary part up): a turn of 120
    degrees about the diagonal."""
    th = -2 * math.pi / 3 * u
    k = np.array([1, 1, 1]) / math.sqrt(3)
    K = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3) + math.sin(th) * K + (1 - math.cos(th)) * K @ K


def scene_space(ax, t, B, lam):
    """The two roots over every setting of the dial, in space: (dial, real part, imaginary part). Two flat branches and a standing ring."""
    a = at(t, cue(B, 3, 'Turn it down') - 0.7, 0.9) * (1 - B.q(6, 2.0, 0.9))
    if a <= 0:
        return None
    tilt = 0.40 * at(t, cue(B, 5, 'step off') - 0.2, 1.5) + 0.60 * at(t, cue(B, 5, 'Turn the picture') + 0.1, 2.2)
    u = 0.42 * tilt + 0.58 * B.q(6, -1.0, 2.6)
    go = B.q(6, -0.9, 2.4)
    cx, cy, sc = lerp(11.5 + 0.2 * tilt, MID, go), lerp(4.35, 4.5, go), lerp(0.56 + 0.08 * tilt, 1.35, go)
    S = Scene3(view(u), cx, cy, sc)
    pr = lambda p: S.project(np.array(p, float).reshape(-1, 3))
    # the page: where both roots are real
    c = pr([[-6.6, -6.2, 0], [6.6, -6.2, 0], [6.6, 6.2, 0], [-6.6, 6.2, 0]])
    ax.add_patch(mp.Polygon(c[:, :2], closed=True, fc='#33405f', ec=GREY, lw=1.2, alpha=0.22 * a * (1 - 0.6 * go), zorder=1))
    for p, q in (([-6.6, 0, 0], [6.6, 0, 0]), ([0, -6.2, 0], [0, 6.2, 0])):
        c = pr([p, q])
        ax.plot(c[:, 0], c[:, 1], color=GREY, lw=1.4, alpha=0.6 * a, zorder=1.1)
    x = np.linspace(SQ, 5.6, 46)
    br = np.column_stack([x + P / x, x, 0 * x])
    y = P / x
    bs = np.column_stack([x + P / x, y, 0 * x])
    show = lambda col, on: mix('#39415a', col, on)
    past = at(t, cue(B, 4, 'Give it any'), 1.6)
    r = 0.085
    run = 1.0
    for sg in (1, -1):
        S.tube(sg * br, r, show(GOLD, run), closed=False, sides=8)
        S.tube(sg * bs, r, show(BLUE, run), closed=False, sides=8)
    th = np.linspace(0, 2 * math.pi, 121)
    if past > 0:
        ring = np.column_stack([2 * SQ * np.cos(th), SQ * np.cos(th), SQ * np.sin(th)])
        S.tube(ring, r * 1.1 * past, YELLOW, sides=8)
    S.draw(ax, a=a, zorder=3)
    # the dial's setting: one upright line that meets the curve at the two roots
    al, be = roots(lam)
    k = at(t, cue(B, 3, 'Turn it down') - 0.4, 0.6) * a
    pts = pr([[lam, al.real, al.imag], [lam, be.real, be.imag]])
    ln = pr([[lam, -6.2, 0], [lam, 6.2, 0]])
    ax.plot(ln[:, 0], ln[:, 1], color=WHITE, lw=1.6, ls=(0, (5, 4)), alpha=0.6 * k * (1 - go), zorder=3.5)
    if abs(al.imag) > 1e-6:
        ax.plot(pts[:, 0], pts[:, 1], color=RED, lw=3, alpha=k, zorder=4)
    glowdot(ax, pts[1, 0], pts[1, 1], BLUE, k, ms=14)
    glowdot(ax, pts[0, 0], pts[0, 1], GOLD, k, ms=14)
    lab = k * (1 - at(t, cue(B, 5, 'its side') - 0.2, 0.7))
    txt(ax, 11.5 - 0.56 * 6.6 + 0.12, 4.35 + 0.28, 'the dial', lab, size=23, color=GREY, slide=0)
    txt(ax, 11.5, 4.35 + 0.56 * 6.2 + 0.28, 'the two roots', lab, size=23, color=GREY, ha='center', slide=0)
    return go


# --------------------------------------------------------------------------------------------------------- the complex plane

def scene_circle(fig, ov, t, B, lam):
    a = B.q(6, 1.4, 0.8)
    if a <= 0:
        return
    al, be = roots(lam)
    out = 1 - B.q(8, 0.2, 0.9)                              # triangle, squares and gold square leave
    z8 = B.q(8, 0.6, 2.6)                                   # zoom out over the primes
    norm = at(t, cue(B, 8, 'and shrink') + 0.2, 1.9)                                 # every circle to one size
    nine = B.q(9, 0.3, 1.6)
    sc = 1.35 * math.exp(math.log(0.185 / 1.35) * z8)
    cx, cy = lerp(lerp(MID, 8, z8), PIC[0], nine), lerp(4.5, PIC[1], nine)
    R1 = lerp(3.0, 3.6, nine)                               # the radius of the common circle on screen
    X = lambda z: (cx + sc * z.real, cy + sc * z.imag)
    th = np.linspace(0, 2 * math.pi, 240)

    # the grid, and the gold grid of the last section
    ag = B.q(7, 0.6, 1.0) * (1 - norm)
    if ag > 0:
        m = int(min(46, 8.4 / sc)) + 1
        g = np.arange(-m, m + 1)
        gx, gy = np.meshgrid(g, g)
        ok = (np.abs(gx * sc) < 8.6) & (np.abs(gy * sc) < 4.7)
        gx, gy = gx[ok], gy[ok]
        ov.plot(cx + sc * gx, cy + sc * gy, 'o', ms=max(1.1, 7 * (sc / 1.35) ** 0.7), color=WHITE, alpha=0.75 * ag, mec='none', zorder=2)
        gg = ((2 * gx + gy) % 5 == 0)
        ov.plot(cx + sc * gx[gg], cy + sc * gy[gg], 'o', ms=13, color=GOLD, alpha=ag * out * at(t, cue(B, 7, 'lands on') + 0.3, 0.7), mec='none', zorder=2.5)
        cell = np.array([0, 2 + 1j, 1 + 3j, -1 + 2j, 0])
        cg = at(t, cue(B, 7, 'another corner') - 0.1, 0.7) * out
        ov.add_patch(mp.Polygon(np.column_stack(X(cell)), closed=True, fc=GOLD, ec='none', alpha=0.20 * cg, zorder=2.4))
        ov.plot(*X(cell), color=GOLD, lw=3.4, alpha=cg, zorder=2.6)

        # the turn that carries the lower root onto the upper one takes the whole grid with it: the same turned grid as before
        tt = cue(B, 7, 'and it makes') - 0.25
        nb = at(t, tt, 0.4) * out * (1 - z8)
        if nb > 0:
            v = ease((t - tt - 0.1) / 1.6)
            w0 = roots(COUNT)[0]
            rot = cmath.exp(-1j * (2 * math.pi - 2 * cmath.phase(w0)) * v)
            z = (gx + 1j * gy)[np.hypot(gx, gy) < 7.5] * rot
            ov.plot(cx + sc * z.real, cy + sc * z.imag, 'o', ms=8, color=BLUE, alpha=nb, mec='none', zorder=2.8)
            z = w0.conjugate() * rot
            arrow(ov, cx, cy, cx + sc * z.real, cy + sc * z.imag, a=nb, color=BLUE, lw=3.6, head=20, zorder=5)
            f = (t - tt - 1.6) / 0.9
            if 0 < f < 1:
                ov.plot(cx + sc * gx[gg], cy + sc * gy[gg], 'o', ms=13 + 18 * f, mfc='none', mec=WHITE, mew=2.2, alpha=(1 - f) * out, zorder=5.5)

    ax = ov
    base = a * (1 - z8)
    ax.plot([cx - 7.4, cx + 7.4], [cy, cy], color=GREY, lw=1.4, alpha=0.7 * a * (1 - 0.6 * z8), zorder=1)
    ax.plot([cx, cx], [cy - 4.0, cy + 4.0], color=GREY, lw=1.4, alpha=0.5 * a * (1 - 0.6 * z8) * (1 - nine), zorder=1)
    txt(ax, 15.3, cy - 0.38, 'real', base * B.q(6, 2.2, 0.8) * (1 - B.q(7, 0.2, 0.8)), size=23, color=GREY, ha='right', slide=0)
    if base > 0:
        glow(ax, cx + sc * SQ * np.cos(th), cy + sc * SQ * np.sin(th), YELLOW, base, lw=3.6, zorder=3)
        tri = a * out * (1 - 0.35 * B.q(7, 0, 1))
        h = lam / 2
        ix, iy = X(al)
        fx, fy = X(complex(h, 0))
        ox, oy = X(0j)
        sq = tri * (1 - B.q(7, 2.4, 0.9))
        s1, s2 = abs(h) * sc, al.imag * sc
        ax.add_patch(mp.Rectangle((min(ox, fx), oy - s1), s1, s1, fc='#4a5a8a', ec=WHITE, lw=1.6, alpha=0.6 * sq, zorder=2.2))
        ax.add_patch(mp.Rectangle((fx if h >= 0 else fx - s2, oy), s2, s2, fc=RED, ec=RED, lw=1.6, alpha=0.42 * sq, zorder=2.2))
        ax.plot([ox, fx], [oy, fy], color=WHITE, lw=4, alpha=tri, zorder=3.3)
        ax.plot([fx, ix], [fy, iy], color=RED, lw=4, alpha=tri, zorder=3.3)
        ax.plot([ox, ix], [oy, iy], color=YELLOW, lw=4, alpha=tri, zorder=3.4)
        bx, by = X(be)
        glowdot(ax, bx, by, BLUE, base, ms=16)
        glowdot(ax, ix, iy, GOLD, base, ms=16)
        lift = 0.36
        txt(ax, (ox + ix) / 2 - lift * math.sin(cmath.phase(al)) * (1 if h >= 0 else -1), (oy + iy) / 2 + lift * abs(math.cos(cmath.phase(al))) + 0.08, r'$\sqrt{5}$', tri * at(t, cue(B, 6, 'with a long') - 0.1, 0.6),
            size=28, color=YELLOW, ha='center', slide=0)

    # every prime of the curve on its own circle, and then all on one
    if B.on(8):
        cm, gen = data()
        aa = B.q(8, 1.0, 1.6)
        p, ap = cm[:, 0].astype(float), cm[:, 1].astype(float)
        z = ap / 2 + 1j * np.sqrt(p - ap * ap / 4)
        ph = np.angle(z)
        r = np.sqrt(p) * sc * (1 - norm) + R1 * norm
        for sgn, col in ((1, GOLD), (-1, BLUE)):
            ax.plot(cx + r * np.cos(ph), cy + sgn * r * np.sin(ph), 'o', ms=lerp(7.5, 8.5, norm), color=col, alpha=0.95 * aa * (1 - nine), mec='none', zorder=4)
        rings = [np.column_stack([cx + q * np.cos(th), cy + q * np.sin(th)]) for q in r]
        ax.add_collection(LineCollection(rings, colors=YELLOW, linewidths=0.8, alpha=0.20 * aa * (1 - 0.8 * norm) * (1 - nine), zorder=1.5))
        glow(ax, cx + R1 * np.cos(th), cy + R1 * np.sin(th), YELLOW, norm, lw=3.2, zorder=3)
        crowd = at(t, cue(B, 8, 'to one size') - 0.3, 1.8)
        if crowd > 0 and nine < 1:
            p, ap = gen[:, 0].astype(float), gen[:, 1].astype(float)
            ph = np.angle(ap / 2 + 1j * np.sqrt(p - ap * ap / 4))
            k = np.arange(len(p))
            f = np.clip(crowd * 1.6 - 0.6 * k / len(p), 0, 1)
            f = f * f * (3 - 2 * f)
            r = R1 + 2.2 * (1 - f)
            for sgn, col in ((1, GOLD), (-1, BLUE)):
                ax.scatter(cx + r * np.cos(ph), cy + sgn * r * np.sin(ph), s=16, c=[np.append(rgb(mix(col, WHITE, 0.35)), v) for v in 0.8 * f * (1 - nine)], edgecolors='none', zorder=3.8)
        # every prime lights its own pair in turn
        n = (t - cue(B, 8, 'to one size') - 0.9) * 22
        if n > 0 and nine < 0.05:
            for m in range(12):
                q = int(n) - m
                if 0 <= q < len(gen):
                    pp, aq = gen[q].astype(float)
                    phq = math.atan2(math.sqrt(pp - aq * aq / 4), aq / 2)
                    for sgn, col in ((1, GOLD), (-1, BLUE)):
                        glowdot(ax, cx + R1 * math.cos(phq), cy + sgn * R1 * math.sin(phq), mix(col, WHITE, 0.4), (1 - m / 12) * (1 - nine / 0.05), ms=11, r=2, zorder=5)
        # what a bigger miss would do: the pair meets on the real line and is torn off the circle. It never happens
        t0, t1, t2 = cue(B, 8, 'A bigger miss') - 0.1, cue(B, 8, 'tear a pair') - 0.1, cue(B, 8, 'For curves') + 0.1
        g = at(t, t0, 0.4) * (1 - at(t, B.e(8) - 0.5, 0.5))
        if g > 0:
            back = at(t, t2, 1.3)
            ph0 = keyed(t, [(t0 + 0.1, 1.05), (t1, 0.0), (t2 + 0.6, 0.0), (t2 + 1.6, 1.05)])
            w = math.exp(0.46 * at(t, t1, 0.9) * (1 - at(t, t2, 0.7)))
            for sgn, col, q in ((1, GOLD, R1 * w), (-1, BLUE, R1 / w)):
                x, y = cx + q * math.cos(ph0), cy + sgn * q * math.sin(ph0)
                off = min(1.0, 6 * (w - 1))
                glowdot(ax, x, y, col, g, ms=17, zorder=6)
                ax.add_patch(mp.Circle((x, y), 0.34, fill=False, ec=RED, lw=3.4, alpha=g * off, zorder=6.5))
            txt(ax, 12.7, cy + 0.75, 'never', at(t, cue(B, 8, 'never happens') - 0.1, 0.4) * g, size=34, color=RED)
            txt(ax, 12.7, cy, 'a theorem', at(t, cue(B, 8, "It's a theorem"), 0.4) * g, size=30, color=GREEN)

    if B.on(9):
        scene_mirror(ax, t, B, cx, cy, R1, nine)


def scene_mirror(ax, t, B, cx, cy, R1, nine):
    """Radius as a power of the prime: zero at the centre, one half on the circle, one at the far end. The swap is the flip about the circle."""
    a = B.q(9, 1.2, 0.9) * (1 - at(t, cue(B, 10, 'starting with') + 0.2, 1.0))
    x_of = lambda s: cx + 2 * R1 * s
    ax.plot([cx, x_of(1)], [cy, cy], color=WHITE, lw=4, alpha=a, zorder=3.2, solid_capstyle='round')
    for s, lab in ((0, '0'), (0.5, r'$\frac{1}{2}$'), (1, '1')):
        ax.plot([x_of(s)] * 2, [cy - 0.16, cy + 0.16], color=YELLOW if s == 0.5 else WHITE, lw=4, alpha=a, zorder=3.3)
        txt(ax, x_of(s) + {0: 0, 0.5: 0.32, 1: -0.28}[s], cy - 0.62, lab, a, size=40 if s == 0.5 else 28, color=YELLOW if s == 0.5 else WHITE, ha='center', slide=0)
    u = np.linspace(-0.62, 0.62, 80)
    ax.plot(cx + 2 * R1 * np.cos(u), cy + 2 * R1 * np.sin(u), color=DIM, lw=1.6, alpha=a * (1 - B.q(10, 0, 1)), zorder=2)
    # the pair: far apart, swapped twice, then together on the mirror and off along it
    c = lambda f: cue(B, 9, f)
    f = keyed(t, [(c('The two powers'), 0.5), (c('The two powers') + 1.0, 0.16), (c('so swapping') - 0.2, 0.36), (c('The circle is') - 0.1, 0.36), (B.e(9) - 0.3, 0.0), (B.s(10) + 30, 0.0)])
    swap = ease((t - c('so swapping') - 0.1) / 1.5)
    g = math.cos(math.pi * swap)
    lift = 1.62 * math.sin(math.pi * swap)
    ph = keyed(t, [(B.e(9) - 0.3, 0.0), (B.e(9) + 2.6, 2.1), (B.e(10) + 0.2, 1.25)])     # the next section starts with this pair at 1.25
    k = at(t, B.s(9) + 1.6, 0.7)
    if f > 1e-6:
        for sgn, col in ((1, GOLD), (-1, BLUE)):
            s = 0.5 + sgn * f * g
            glowdot(ax, x_of(s), cy + sgn * lift, col, k, ms=18, zorder=6)
    else:
        for sgn, col in ((1, GOLD), (-1, BLUE)):
            glowdot(ax, cx + R1 * math.cos(ph), cy + sgn * R1 * math.sin(ph), col, k, ms=18, zorder=6)
    q = at(t, c('so swapping') - 0.2, 0.5) * (1 - at(t, c('The circle is') - 0.2, 0.6))
    if q > 0:                                               # the flip: always the same curved double arrow
        ax.add_patch(mp.FancyArrowPatch((x_of(0.5 - f), cy + 0.42), (x_of(0.5 + f), cy + 0.42), connectionstyle='arc3,rad=-0.55', arrowstyle='<|-|>',
                                        mutation_scale=24, lw=3, color=WHITE, alpha=q, zorder=5))
        ax.plot([x_of(0.5)] * 2, [cy + 0.2, cy + 2.6], color=YELLOW, lw=2, ls=(0, (4, 4)), alpha=0.8 * q, zorder=4.5)
    txt(ax, x_of(1) + 0.45, cy, 'power of\nthe prime', a * (1 - B.q(10, 0, 0.8)), size=24, color=GREY, slide=0)
    out = 1 - at(t, cue(B, 10, 'starting with') + 0.2, 1.0)
    txt(ax, 8.6, 7.0, "Ramanujan's bound", at(t, cue(B, 10, 'Ramanujan') - 0.1, 0.7) * out, size=40, color=YELLOW)
    txt(ax, 8.6, 6.2, 'for curves: a theorem', B.q(10, 1.4, 0.8) * out, size=26, color=GREEN)
    txt(ax, 8.6, 5.6, 'for the waves ahead: open', B.q(10, 1.9, 0.8) * out, size=26, color=RED)
    dark = at(t, cue(B, 10, 'another way') + 0.3, 2.4)
    if dark > 0:                                            # the inside goes dark: the next section's hole
        ax.add_patch(mp.Circle((cx, cy), R1 * 0.985, fc='#000000', ec='none', alpha=dark, zorder=5))
        th = np.linspace(0, 2 * math.pi, 200)
        glow(ax, cx + R1 * np.cos(th), cy + R1 * np.sin(th), mix(YELLOW, GOLD, dark), dark, lw=5, r=6, zorder=5.2)


def draw(fig, t, B):
    ax = cam(fig)
    heading(ax, 'One quadratic, and its edge', B.a(0, 0.8) * (1 - B.q(1, 0, 1.0)))
    lam = lam_at(t, B)
    scene_count(ax, t, B)
    waiting_box(ax, t, B)
    aq = B.q(2, 0.55, 0.6) * (1 - B.q(8, 0.0, 0.7))
    up = B.q(3, -0.4, 1.2)
    quadratic(ax, lerp(4.35, 2.72, up), lerp(6.15, 8.02, up), lam, aq, size=lerp(64, 34, up), own=float(t >= B.s(2) + 1.25), back=B.q(6, 0, 1))
    if B.on(2) and not B.on(3):                             # the prime, at the end
        e = math.exp(-((t - cue(B, 2, 'the prime at') - 0.45) / 0.45) ** 2)
        ax.add_patch(mp.Circle((4.35 + 3.88 * 64 / 34, 6.15), 0.75, fill=False, ec=WHITE, lw=3, alpha=e, zorder=5))
    dial(ax, 1.35, lerp(6.6, 7.9, up), 0.80, lam, at(t, cue(B, 2, 'Whatever') - 0.3, 0.6) * (1 - B.q(8, 0.0, 0.7)))
    scene_fence(ax, t, B, lam)
    scene_space(ax, t, B, lam)
    scene_circle(fig, ax, t, B, lam)
