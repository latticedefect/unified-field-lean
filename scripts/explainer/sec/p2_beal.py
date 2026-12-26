"""Beal: flags at every prime, and a plane with room for only two of them.

The proof in one picture. A difference of two fourth powers a^4 - b^4 = (a - b)(a + b)(a - ib)(a + ib) is a product of four lines of the
plane evaluated at one point. If a power p^m divides it, then at p the point (a, b) lies on one of the lines exactly, as seen on the
p^m x p^m torus: that is a flag (a line, with a depth). Two of the lines can be chosen at will; every other line is a combination of
those two, and adding scrambles primes. The proof's inequality is that budget: the flags at all primes together, repeats only, go no
deeper than about two lines' worth. In a counterexample every prime is repeated at least four times, on all four lines, and a little
more than half of each still counts: more than two. The viewer should come away with "a plane has only two directions".

The proof, last step first (all under Ports/OpenaiErh/OAI/NumberTheory/Beal):
1. Main.lean:31 `conjecture` <- Signatures.lean `conjecture_of_signature_families`: a counterexample makes a^x, b^y, c^z pairwise coprime
   (`PrimitiveSum`), and each exponent may be cut to 4 or an odd prime (`shrink`). No elliptic curve and no Galois representation enters.
2. Exponents >= 4 (Pair.lean `allFour`): with T = U + V the three powers, T < 2^74 (Cyclic/Rational.lean `c4`), then a verified search.
3. That bound: r^4 = X/Y with X = U, Y = -V, so 1 - r^4 = T/V. K is a Galois number field holding r and i, totally complex
   (Cyclic/Bridge.lean:35). The vector is y = (1 - r, i(1 + r)) (`Shape.row`); it lies on an integer line exactly when r^4 = 1.
4. At a prime with p^m || T, r is p^m-close to one fourth root of one (LocalNearest, `exists_near_target`), so y is p^m-close to one of the
   four lines and its p-derivative p^(m-1)-close (`TargetRow.slope`, `JBound`): the flag, of depth c = m, d = m - 1. At a prime of U or V the
   fourth root would cost 1 - v/4 (`Fiber.Pays`, `inactive`), nothing when v >= 4. All other primes carry the null flag.
5. Each flag may tip the plane's grid by a weight w: w/2 deeper along one coordinate, w/2 shallower along the other (`flagTaps`,
   Calibration/Move.lean `flagH`), as long as no line gets more than half of all the tipping (`Stable`). SpectralBound/Inequality.lean:21
   `inequality` then bounds the sum of the gains by the logarithm of the area spanned by y and its conjugates (`Input.j`), which is twice the
   logarithm of the length of y: two lines' worth. It is proved with the plane price of the ERH proof (Cone/PriceModel.lean).

Claims:
- a flag is a primitive integer line alpha of a 2 x 2 unimodular matrix with a depth c, planted at a finite place -> Spectral.lean `Flag`
- at p and level k, lying on the flag is lying in the lattice {z : p^k | cross z}, i.e. on the line of the torus (Z/p^k)^2
  -> Vendor/Whole/Dec24/SpectralShtuka/SpectralShtuka.lean `mem_flagLattice`, `fits_mem`; the depth is k log p, `flagMod_degChange`
- the toy: 17^4 - 8^4 = 9 * 25 * 353; 17 - 8 = 9 steps to the line a = b, 17 + 8 = 25 steps to a = -b along the point's row -> computed
- "every other line is a sum of those two": (a - b)^2 + (a + b)^2 = 2 (a^2 + b^2), here 9^2 + 25^2 = 2 * 353, 353 prime -> computed
- the fourth roots of one are lines of Z^2: 1, -1 the axes, i, -i the diagonals; six lines for the hexagonal form a^2 + ab + b^2
  -> Cyclic/Directions.lean `short`, `long_square`, `long_hex`; for r = e^(it) the line turns by t/2 -> computed from `Shape.row`
- a prime of the sum pins r to one line; a prime of the other two would cost, and is free at multiplicity >= 4 -> step 4 above; the beads of
  beat 6 (and of beats 0 and 8) are a schematic drawing, since no such triple exists
- the budget -> SpectralBound/Inequality.lean `inequality`, Cyclic/BridgeBounds.lean `Admissible.bound`, Cyclic/Global.lean `Global`; for fourth
  roots the size is log(sqrt U + sqrt V), about half of log T; one line's worth is a quarter of log T; one line alone: `total_depth`
- what counts of p^m per copy: 0 at m = 1, 0.359, 0.4997, 0.546 at m = 2, 3, 4 -> `counted` below, the formula Cyclic/Local.lean `score` at
  q = 21/8, c = m, d = m - 1, averaged over a short and a long flag; 0.54638 for m >= 4 is Cyclic/FiberNumbers.lean `valid_four`
- the seesaw: 0.54638 log T <= log(sqrt U + sqrt V) + 2.020, so T < 2^74 -> Cyclic/Rational.lean `c4`, `expense_four`; its tilt is computed
  from this formula, and that each of the four lines brings one line's worth holds up to a constant
- the sums below 2^74 are searched by a verified finite computation -> Pair/Rectangles.lean `rectFour`; the case 4, 4, 4 is Mathlib's Fermat
- signatures with a cube: the hexagonal grid (`c6`, `c3`) and descents (Fifth, TwoCubes, Edwards, Mordell, Klein), then finite checks -> Main.lean:31
- the sample of beat 7: all coprime a > b >= 1, a <= 1000, odd primes only (the constant already pays for the prime two) -> `prepare`
- 17 = 122 and 8 = 022 in base three, 103 = 10211 and 22 = 00211: the last digits agree as far as the power of three in a - b -> computed
Changed from the last cut: "every place of a cleverly chosen number system", "tilts must balance", "one flag tilts too far" -> the flags are
lines with a depth; no single flag is at fault, all of them together exceed the budget; the field is Galois and totally complex (the notes said
CM); the inequality leaves a finite range (below 2^74 for exponents >= 4) which is searched. The ring of eight parallelograms is replaced.
"""
import math
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp
from kit import *

TITLE = 'Beal: a plane has only two directions'
BEATS = [
    "Suppose Beal fails. Three powers, all above the square, share no prime, and two of them add up to the third. What breaks?",
    "Write it as a difference, and start with plain fourth powers. A difference of two fourth powers splits into factors, and the first two each say how far one point of the plane is from one line.",
    ("Look through a single prime. It sees only remainders, so the plane wraps up into a doughnut. And there, the point lies exactly on the line.", 2.4),
    ("That is a flag: this prime, this line, and a depth, one step for every copy of the prime. Another prime can pin the same point to another line.", 0.6),
    "You can choose two of the lines as you like. But in a plane, every other line is a sum of those two. And adding scrambles primes.",
    "For other exponents, divide the two smaller powers and take a fourth root, in a number system big enough to hold it. "
    "The fourth roots of one play the part of the lines: the axes and the diagonals of a square grid.",
    ("Now sort the primes. Every prime in the sum pins our root to one of those lines. Primes in the other two would charge a fee for taking a root. "
     "But each of them is there at least four times, so the root comes free.", 0.4),
    "And here is the wall the proof builds. Whatever the point, all its flags together, counting only repeats, go no deeper than about two lines' worth.",
    ("A counterexample brings all four lines. Of each one, the proof can count a little more than half. And four of those are more than two.", 1.6),
    ("So past a certain size none can exist, and below it a computer has checked them all. "
     "Cubes go the same way on a hexagonal grid, with some classical help.", 0.6),
    ("Notice what close meant here: agreeing in more and more digits, written in that prime. The next proof lives on exactly that.", 0.8),
]

PC = {2: BLUE, 3: GOLD, 5: BLUE, 7: PINK}
PALE = '#c4c8d4'
A0, B0 = 17, 8


def bead(ax, x, y, p, r=0.3, a=1.0, c=None, z=6):
    if a <= 0.01:
        return
    c = c or PC.get(p, PALE)
    ax.add_patch(mp.Circle((x, y), r, facecolor=c, edgecolor=mix(c, '#000000', 0.35), lw=1.0, alpha=a, zorder=z))
    ax.add_patch(mp.Circle((x - 0.3 * r, y + 0.34 * r), 0.3 * r, color=WHITE, alpha=0.28 * a, lw=0, zorder=z + 0.05))
    if p:
        s = str(p)
        ax.text(x, y - 0.03 * r, s, color=BG, fontsize=r * (62 if len(s) == 1 else 48 if len(s) == 2 else 36 if len(s) == 3 else 26), ha='center',
                va='center', alpha=a, fontweight='bold', zorder=z + 0.1)


def row_xy(n, cx, cy, r, gap=2.25):
    return [(cx + (k - (n - 1) / 2) * gap * r, cy) for k in range(n)]


def factor(n):
    f, p = [], 2
    while p * p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 1
    return f + ([n] if n > 1 else [])


# ------------------------------------------------------------------------------------------------- the proof's own numbers

def counted(m):
    """What the proof counts of a prime power p^m, in units of log p (Local.score at q = 21/8, averaged over a short and a long flag)."""
    q = 21 / 8
    g = [2 * (math.exp(-s / 2) * math.sqrt(q) * math.sqrt((m - 1) * (m + 1)) - m) / (q - 1) for s in (0.0, math.log(2) / 2)]
    return max(0.0, sum(g) / 2)


J4 = counted(4) / 4                                   # 0.5464 (FiberNumbers.valid_four proves 0.54638)
LOSS = 0.5 * math.log(2) + 2.020                      # log(sqrt U + sqrt V) <= (log T + log 2)/2, plus expense_four


def prepare(work):
    path = data_path(work, 'p2_beal.npz')
    if os.path.exists(path):
        return
    N = 1000
    M = 2 * N * N + 1
    G = np.zeros(M + 1)                                # sum over odd p with p^m || n of counted(m) log p
    for p in primes_upto(int(math.isqrt(M)) + 1):
        if p == 2:
            continue
        v, m = p * p, 2
        while v <= M:
            G[v::v] += (counted(m) - counted(m - 1)) * math.log(p)
            v, m = v * p, m + 1
    rows = []
    for a in range(2, N + 1):
        b = np.arange(1, a)
        b = b[np.gcd(a, b) == 1]
        g = G[a - b] + G[a + b] + G[a * a + b * b]
        h = 0.5 * np.log(a * a + b * b)
        rows.append(np.stack([np.full(len(b), a), b, g / h], axis=1))
    R = np.concatenate(rows)
    np.savez(path, R=R)


@lru_cache(maxsize=1)
def sample():
    R = np.load(data_path(workdir(), 'p2_beal.npz'))['R']
    big = R[R[:, 0] > 60]
    top = big[np.argsort(-big[:, 2])]
    rng = np.random.default_rng(4)
    mid = big[rng.integers(0, len(big), 6)]
    show = [mid[0], top[60], mid[1], top[12], mid[2], top[5], mid[3], top[0]]
    return len(R), float(R[:, 2].max()), [(int(r[0]), int(r[1]), float(r[2])) for r in show]


# ---------------------------------------------------------------------------------------------------- beat 0: the suspects

def scene_suspect(ax, t, B):
    a = B.win(0, 0, 0.6)
    if a <= 0:
        return
    # three towers: x, y, z equal columns, no colour shared (schematic)
    specs = [(3.0, 4, 2, TEAL), (7.6, 5, 2, PURPLE), (12.6, 4, 4, PINK)]
    r = 0.27
    for g, (cx, e, h, c) in enumerate(specs):
        for i in range(e):
            for k in range(h):
                ap = stagger(B.q(0, 0.2 + 0.7 * g, 1.4), i * h + k, e * h, 0.7)
                cc = c if k % 2 == 0 else mix(c, WHITE, 0.45)
                bead(ax, cx + (i - (e - 1) / 2) * 2.55 * r, 3.5 + 2.2 * r * k + 0.6 * (1 - ap), 0, r, a * ap, c=cc)
        txt(ax, cx, 2.2, (r'$a^{\,x}$', r'$b^{\,y}$', r'$c^{\,z}$')[g], a * B.q(0, 0.2 + 0.7 * g, 0.7), size=50, ha='center', va='baseline')
    for x, s in ((5.2, '+'), (10.3, '=')):
        txt(ax, x, 2.2, s, a * B.q(0, 0.9, 0.7), size=44, color=GREY, ha='center', va='baseline')
    txt(ax, 8.0, 7.1, 'no prime in common', a * B.q(0, 3.0, 0.8), size=30, color=RED, ha='center')
    txt(ax, 15.4, 0.95, 'schematic', a, size=14, color=DIM, ha='right')


# --------------------------------------------------------------------------------------------- beats 1, 2: the plane, wrapped

def plane_lines(ax, P, a, lw=3.0, ga=1.0, ba=1.0):
    e = 40
    glow(ax, *zip(P(-e, -e), P(e, e)), GOLD, a=a * ga, lw=lw)
    glow(ax, *zip(P(-e, e), P(e, -e)), BLUE, a=a * ba, lw=lw)


def scene_plane(ax, t, B):
    a = B.a(1, 0.8)
    L2 = B.e(2) - B.s(2)
    if a <= 0 or t > B.s(2) + 0.62 * L2:
        return
    s = 0.385
    wrap = B.q(2, 0.10 * L2, 1.0)                          # tiles appear
    fold = B.q(2, 0.30 * L2, 1.9)                          # tiles slide onto one
    zoom = B.q(2, 0.30 * L2 + 1.2, 1.3)
    s1 = lerp(s, 5.6 / 9, zoom)
    ox, oy = lerp(8.0 - s * 8.0, 8.0 - 4.5 * s1, zoom), lerp(3.7 - s * 5.2, 4.5 - 4.5 * s1, zoom)
    P = lambda x, y: (ox + s1 * x, oy + s1 * y)
    fade = 1 - B.q(2, 0.55 * L2, 0.06 * L2)
    ga = a * (1 - fold)
    gx, gy = np.meshgrid(np.arange(-14, 32), np.arange(-7, 20))
    ax.scatter(*P(gx.ravel(), gy.ravel()), s=9, color=DIM, alpha=0.75 * ga, lw=0, zorder=1)
    L1 = B.e(1) - B.s(1)
    g1, b1 = B.q(1, 0.57 * L1, 1.0), B.q(1, 0.66 * L1, 1.0)
    e = 40
    if g1 > 0:
        glow(ax, *zip(P(-e * g1, -e * g1), P(e * g1, e * g1)), GOLD, a=ga * min(1, 3 * g1), lw=3)
    if b1 > 0:
        glow(ax, *zip(P(-e * b1, e * b1), P(e * b1, -e * b1)), BLUE, a=ga * min(1, 3 * b1) * (1 - wrap), lw=3)
    # the tiles of side 9 and their copies of the gold line, sliding onto the tile at the origin
    if wrap > 0:
        for i in range(-2, 4):
            for j in range(-1, 3):
                x0, y0 = 9 * i * (1 - fold), 9 * j * (1 - fold)
                own = (i, j) == (0, 0)
                al = a * wrap * (1.0 if own else 1 - fold) * fade
                X0, Y0 = P(x0, y0)
                ax.add_patch(mp.Rectangle((X0, Y0), 9 * s1, 9 * s1, fc='#1b2435', ec=GREY, lw=1.3, alpha=0.55 * al, zorder=1.5))
                ax.plot(*zip(P(x0, y0), P(x0 + 9, y0 + 9)), color=GOLD, lw=2.4 + 1.2 * fold, alpha=al, zorder=2)
        if fold > 0:
            k = np.arange(0, 10)
            kx, ky = np.meshgrid(k, k)
            ax.scatter(*P(kx.ravel(), ky.ravel()), s=9 + 14 * zoom, color=GREY, alpha=0.7 * a * fold * fade, lw=0, zorder=2.2)
    # the point and its two distances
    px, py = P(A0 - 9 * fold, B0)
    da = a * (1 - B.q(2, 0.0, 0.8))
    glowdot(ax, px, py, YELLOW, a * B.q(1, 0.50 * L1, 0.6) * fade, ms=15, zorder=6)
    m1, m2 = B.q(1, 0.70 * L1, 0.9), B.q(1, 0.79 * L1, 1.0)
    for m, d, dy, c, n in ((m1, 9, 0.0, GOLD, '9'), (m2, 25, -0.0, BLUE, '25')):
        if m > 0:
            q = P(A0 - d * m, B0 + (0.18 if d == 9 else -0.18))
            q0 = P(A0, B0 + (0.18 if d == 9 else -0.18))
            ax.plot([q0[0], q[0]], [q0[1], q[1]], color=c, lw=5, alpha=da, zorder=4)
            xm = P(A0 - (4.5 if d == 9 else 17.5), B0)[0]
            txt(ax, xm, py + (0.42 if d == 9 else -0.45), n, da * m, size=30, color=c, ha='center')
    txt(ax, px + 0.35, py + 0.35, f'({A0}, {B0})', da * B.q(1, 0.50 * L1, 0.6), size=24, color=YELLOW)
    fa = da * B.q(1, 0.02 * L1, 0.8)
    if fa > 0:
        up, sp = B.q(1, 0.34 * L1, 1.1), B.q(1, 0.38 * L1, 1.0)
        ax.add_patch(mp.Rectangle((0, 7.05), 16, 1.95, color=BG, alpha=0.88 * fa * up, zorder=7, lw=0))
        ax2 = world(ax.figure)
        ax2.patch.set_alpha(0)
        ax2.set_zorder(5)
        y, sz = lerp(4.7, 8.05, up), lerp(60, 38, up)
        X = 8.0
        if sp < 0.02:
            sw = B.q(1, 0.22 * L1, 0.7)
            formula(ax2, X, y, [(r'$a^x$', WHITE), (r'$=$', GREY), (r'$c^z$', WHITE), (r'$-$', GREY), (r'$b^y$', WHITE)], fa * (1 - sw), size=sz, gap=0.25)
            formula(ax2, X, y, [(r'$a^4-b^4$', WHITE)], fa * sw, size=sz)
        else:
            show = lambda c: mix(BG, c, sp)
            formula(ax2, X, y, [(r'$a^4-b^4$', WHITE), (r'$=$', show(GREY)), (r'$(a-b)$', show(mix(WHITE, GOLD, g1))), (r'$(a+b)$', show(mix(WHITE, BLUE, b1))),
                                (r'$(a^2+b^2)$', show(PALE))], fa * min(1, 0.3 + sp), size=sz, gap=0.16)
        formula(ax2, 8.0, 7.35, [(r'$17^4-8^4$', WHITE), (r'$=$', GREY), (r'$9$', GOLD), (r'$\times$', GREY), (r'$25$', BLUE), (r'$\times$', GREY),
                                 (r'$353$', PALE)], da * m2, size=30, gap=0.16)
    if B.on(2):
        la = a * wrap * fade
        for k, (x, y) in enumerate(row_xy(2, 2.0 if zoom < 0.01 else 2.0, 7.7, 0.42)):
            ax.add_patch(mp.Circle((x, y), 0.5, color=BG, alpha=0.8 * la, lw=0, zorder=5.8))
            bead(ax, x, y, 3, 0.42, la)


# ------------------------------------------------------------------------------------------------------------- the torus

R1, R2 = 1.95, 0.88                                       # the doughnut's two radii


def torus_pt(u, v, k1, k2, W, roll=0.0):
    """The square tile (u, v) in [0,1]^2 of side W, curled: k1 closes it into a tube, k2 closes the tube into a torus."""
    u, v = np.asarray(u, float), np.asarray(v, float)
    Lv = lerp(W, 2 * math.pi * R2, k1)
    Lu = lerp(W, 2 * math.pi * R1, k2)
    if k1 < 1e-3:
        y, z = Lv * (v - 0.5), np.zeros_like(v)
    else:
        rho, ph = Lv / (2 * math.pi * k1), 2 * math.pi * k1 * (v - 0.5) + roll
        y, z = rho * np.sin(ph), rho * np.cos(ph) - rho * (1 - k1)
    if k2 < 1e-3:
        return np.stack(np.broadcast_arrays(Lu * (u - 0.5), y, z), axis=-1)
    big, th = Lu / (2 * math.pi * k2), 2 * math.pi * k2 * (u - 0.5)
    return np.stack(np.broadcast_arrays((big + z) * np.sin(th), y, (big + z) * np.cos(th) - big * (1 - k2)), axis=-1)


def torus(ax, cx, cy, sc, n, sign, pt, col, k1, k2, W, yaw, pitch, a, roll=0.0, dots=True):
    """The n x n torus with the flag's line v = sign * u through it and the point pt = (a, b) mod n."""
    S = Scene3(rot3(yaw * k2, pitch), cx, cy, sc)
    g = np.linspace(0, 1, 61), np.linspace(0, 1, 37)
    u, v = np.meshgrid(*g, indexing='ij')
    X = torus_pt(u, v, k1, k2, W, roll)
    S.surface(X[..., 0], X[..., 1], X[..., 2], '#31425f', a=1.0, spec=0.25, ambient=0.35)
    if a < 1:                                             # a tile arriving: fade as a whole
        pass
    s = np.linspace(0, 1, 160)
    vv = s if sign > 0 else 1 - s

    def lift(u, v, d=0.045):
        """The surface point, moved off the surface along the outer normal."""
        e = 1e-3
        p = torus_pt(u, v, k1, k2, W, roll)
        nn = np.cross(torus_pt(u + e, v, k1, k2, W, roll) - p, torus_pt(u, v + e, k1, k2, W, roll) - p)
        nn /= np.linalg.norm(nn, axis=-1, keepdims=True)
        return p + d * nn, nn
    C, _ = lift(s, vv, 0.03)
    S.tube(C, 0.05, col, closed=False, sides=8, spec=0.4, ambient=0.55, bias=0.03)
    S.draw(ax, a=a)
    if dots:
        k = np.arange(n) / n
        ku, kv = (w.ravel() for w in np.meshgrid(k, k))
        Q, nn = lift(ku, kv, 0.02)
        nz = (nn @ S.R.T)[:, 2]
        # a dot is seen when its normal faces the eye (the far inner wall is hidden by the hole's rim only at grazing angles)
        pr = S.project(Q)
        al = np.clip(nz * 2.2, 0, 1)
        ax.scatter(pr[:, 0], pr[:, 1], s=(11 if n < 12 else 4) * (0.4 + 0.6 * al), color=GREY, alpha=0.75 * a * al, lw=0, zorder=4)
    q, nn = lift(np.array([pt[0] % n / n]), np.array([pt[1] % n / n]), 0.10)
    pr = S.project(q)[0]
    vis = float(np.clip(0.35 + 2.0 * (nn @ S.R.T)[0, 2], 0.25, 1))
    glowdot(ax, pr[0], pr[1], YELLOW, a * vis, ms=14 * (sc ** 0.5), zorder=6)


def scene_torus(ax, t, B):
    L2 = B.e(2) - B.s(2)
    t0 = B.s(2) + 0.56 * L2
    if t < t0 or t > B.s(4) + 1.2:
        return
    a = ease((t - t0) / (0.05 * L2)) * (1 - B.q(4, -0.1, 0.9))
    k1, k2 = ease((t - t0 - 0.3) / 1.5), ease((t - t0 - 1.5) / 1.7)
    mv = B.q(3, 0.1, 1.2)
    spin = 0.22 * (t - t0)
    yaw = -2 * math.pi * (8 / 9 - 0.5) + 0.55 * math.sin(0.55 * (t - t0 - 3.0))
    sc = lerp(1.35, 1.12, mv)
    torus(ax, lerp(8.0, 4.2, mv), lerp(4.5, 5.0, mv), sc, 9, 1, (A0, B0), GOLD, k1, k2, 5.6 / 1.35, yaw, 0.80 * k2, a, roll=-1.35 * k2)
    L3 = B.e(3) - B.s(3)
    b2 = B.q(3, 0.50 * L3, 0.6) * (1 - B.q(4, -0.1, 0.9))
    if b2 > 0:
        c1, c2 = B.q(3, 0.50 * L3, 1.0), B.q(3, 0.50 * L3 + 0.7, 1.2)
        yaw2 = -2 * math.pi * (17 / 25 - 0.5) + 0.45 * math.sin(0.55 * (t - B.s(3) - 4.0))
        torus(ax, 11.8, 5.0, 1.22, 25, -1, (A0, B0), BLUE, c1, c2, 4.4, yaw2, 0.80 * c2, b2, roll=2.35 * c2)
    # what a flag is: the prime, the line, the depth
    for x, col, p, sg, k in ((4.2, GOLD, 3, 1, B.q(3, 0.16 * L3, 0.7)), (11.7, BLUE, 5, -1, B.q(3, 0.70 * L3, 0.7))):
        al = k * (1 - B.q(4, -0.1, 0.9))
        if al <= 0:
            continue
        for q, y in enumerate((1.75, 1.05)):
            bead(ax, x - 0.75, y, p, 0.32, al * ease(1.6 * k - 0.5 * q))
        ax.add_patch(mp.Rectangle((x + 0.15, 0.85), 1.1, 1.1, fc='#1b2435', ec=GREY, lw=1.2, alpha=al))
        ax.plot([x + 0.15, x + 1.25], [0.85, 1.95][::sg], color=col, lw=4, alpha=al)
        txt(ax, x - 1.35, 1.4, 'depth', al, size=20, color=GREY, ha='right')
        txt(ax, x + 1.5, 1.4, 'line', al, size=20, color=GREY, ha='left')
    txt(ax, 8.0, 8.1, 'a flag at each prime', B.q(3, 0.05 * L3, 0.8) * (1 - B.q(4, -0.1, 0.9)), size=28, color=YELLOW, ha='center')


# ------------------------------------------------------------------------------------- beat 4: two directions, and their sums

def scene_two(ax, t, B):
    a = B.win(4, 4, 0.7)
    if a <= 0:
        return
    L = B.e(4) - B.s(4)
    cx, cy = 4.3, 4.5
    g = np.arange(-4, 5) * 0.72
    gx, gy = np.meshgrid(g, g)
    ax.scatter(cx + gx.ravel(), cy + gy.ravel(), s=9, color=DIM, alpha=0.7 * a, lw=0)
    e1, e2 = np.array([1.0, 1.0]) / math.sqrt(2), np.array([1.0, -1.0]) / math.sqrt(2)
    u1, u2 = B.q(4, 0.1, 0.8), B.q(4, 0.6, 0.8)
    for e, c, u in ((e1, GOLD, u1), (e2, BLUE, u2)):
        ax.plot([cx - 3.2 * u * e[0], cx + 3.2 * u * e[0]], [cy - 3.2 * u * e[1], cy + 3.2 * u * e[1]], color=c, lw=2, alpha=0.5 * a)
        arrow(ax, cx, cy, cx + 2.0 * u * e[0], cy + 2.0 * u * e[1], a * min(1, 3 * u), c, lw=4, head=24)
    s = B.q(4, 0.30 * L, 0.8)
    if s > 0:
        th = 0.5 + 1.15 * (t - B.s(4) - 0.30 * L)
        p, q = 2.3 * math.cos(th), 2.3 * math.sin(th)
        v = p * e1 + q * e2
        ax.plot([cx, cx + p * e1[0], cx + v[0]], [cy, cy + p * e1[1], cy + v[1]], color=GOLD, lw=2, ls=(0, (4, 3)), alpha=0.8 * a * s)
        ax.plot([cx + p * e1[0], cx + v[0]], [cy + p * e1[1], cy + v[1]], color=BLUE, lw=2.4, ls=(0, (4, 3)), alpha=a * s)
        ax.plot([cx - 1.35 * v[0], cx + 1.35 * v[0]], [cy - 1.35 * v[1], cy + 1.35 * v[1]], color=PALE, lw=2, alpha=0.4 * a * s)
        arrow(ax, cx, cy, cx + v[0], cy + v[1], a * s, PALE, lw=4, head=24)
    # the same in numbers: the third factor is a sum of the first two, squared
    f = B.q(4, 0.40 * L, 0.7)
    X = 11.9
    formula(ax, X, 6.9, [(r'$(a-b)^2$', GOLD), (r'$+$', GREY), (r'$(a+b)^2$', BLUE), (r'$=$', GREY), (r'$2(a^2+b^2)$', PALE)], a * f, size=30, gap=0.12)
    hit = B.s(4) + 0.80 * L
    fl = ease((t - hit + 0.7) / 0.7)
    r = 0.34
    if t < hit:
        for k, (x, y) in enumerate(row_xy(4, X - 1.9, 4.4, r) + row_xy(4, X + 1.9, 4.4, r)):
            bead(ax, lerp(x, X, fl ** 2), y, 3 if k < 4 else 5, r, a * stagger(B.q(4, 0.46 * L, 1.0), k, 8))
        txt(ax, X, 4.4, '+', a * f * (1 - fl), size=36, color=GREY, ha='center')
    else:
        w = (t - hit) / 1.2
        if w < 1:
            rng = np.random.default_rng(2)
            an, sp = rng.uniform(0, 2 * math.pi, 40), rng.uniform(0.4, 1.0, 40)
            ax.scatter(X + 2.6 * sp * ease_out(w) * np.cos(an), 4.4 + 2.6 * sp * ease_out(w) * np.sin(an), s=34 * (1 - w) + 2, color=WHITE,
                       alpha=a * (1 - w), lw=0)
        g_ = ease((t - hit) / 0.4)
        bead(ax, X - 0.75, 4.4, 2, 0.45, a * g_, c=PALE)
        bead(ax, X + 0.55, 4.4, 353, 0.7, a * g_)


# ----------------------------------------------------------------------- beats 5, 6 and 9: roots of one and the lines of a grid

def scene_roots(ax, t, a, theta, hexa, seen, left=1.0):
    """Left: the unit circle, its 4 (or 6) roots of one and the point z = e^(i theta). Right: the grid, and the line of z, turned by theta/2.
    hexa in [0, 1] shears the square grid into the hexagonal one."""
    if a <= 0:
        return
    cx, cy, r = 4.1, 4.4, 2.35
    ph = np.linspace(0, 2 * math.pi, 240)
    al_ = a * left
    ax.plot(cx + r * np.cos(ph), cy + r * np.sin(ph), color=YELLOW, lw=2.4, alpha=0.8 * al_)
    ax.plot([cx - 2.9, cx + 2.9], [cy, cy], color=DIM, lw=1, alpha=al_)
    ax.plot([cx, cx], [cy - 2.9, cy + 2.9], color=DIM, lw=1, alpha=al_)
    gx, gy, s = 11.7, 4.4, lerp(0.95, 0.90, hexa)
    b2 = np.array([lerp(0, 0.5, hexa), lerp(1, 3 ** 0.5 / 2, hexa)])
    k = np.arange(-9, 10)
    m, n = np.meshgrid(k, k)
    x, y = s * (m + n * b2[0]), s * n * b2[1]
    ok = (np.abs(x) < 3.75) & (np.abs(y) < 3.35)
    ax.scatter(gx + x[ok], gy + y[ok], s=26, color=GREY, alpha=0.75 * a, lw=0)
    base = math.atan2(b2[1], b2[0])                       # z = 1 is the line of the second basis vector
    for nr, w in ((4, 1 - hexa), (6, hexa)):
        for j in range(nr):
            th = 2 * math.pi * j / nr
            al = a * w * (1.0 if j <= seen else 0.0)
            if w <= 0.01:
                continue
            glowdot(ax, cx + r * math.cos(th), cy + r * math.sin(th), GOLD, al_ * w, ms=12)
            d = base + th / 2
            R = 3.55 if abs(math.sin(d)) < 0.9 else 3.3
            glow(ax, [gx - R * math.cos(d), gx + R * math.cos(d)], [gy - R * math.sin(d), gy + R * math.sin(d)], GOLD, a=al * 0.9, lw=2.6)
    d = base + theta / 2
    R = 3.4
    ax.plot([gx - R * math.cos(d), gx + R * math.cos(d)], [gy - R * math.sin(d), gy + R * math.sin(d)], color=WHITE, lw=2.6, alpha=al_, zorder=5)
    zx, zy = cx + r * math.cos(theta), cy + r * math.sin(theta)
    ax.plot([cx, zx], [cy, zy], color=WHITE, lw=1.8, alpha=0.7 * al_)
    glowdot(ax, zx, zy, WHITE, al_, ms=13, zorder=7)


def scene_grid(ax, t, B):
    a = B.win(5, 6, 0.7)
    if a <= 0:
        return
    L = B.e(5) - B.s(5)
    w = (0.56 * L) / 4
    u = max(0.0, (t - B.s(5) - 0.40 * L) / w)
    k = min(3, int(u))
    th = (math.pi / 2) * (k + ease(min(1.0, (u - k) / 0.72)))
    left = 1 - B.q(6, -0.2, 0.8)
    scene_roots(ax, t, a, th, 0.0, 0 if u <= 0 else k + (1 if (u - k) > 0.70 else 0), left=left)
    for j, s in enumerate(('1', 'i', '−1', '−i')):
        q = 2 * math.pi * j / 4
        txt(ax, 4.1 + 2.85 * math.cos(q) + (0.12 if j % 2 else 0), 4.4 + 2.85 * math.sin(q) + (0.12 if j % 2 == 0 else 0), s, a * left, size=26, color=GOLD, ha='center')
    txt(ax, 4.1, 8.1, 'fourth roots of one', a * left * B.q(5, 0.38 * L, 0.8), size=24, color=GOLD, ha='center')
    txt(ax, 11.7, 8.1, 'lines of the square grid', a * B.q(5, 0.55 * L, 0.8), size=24, color=GOLD, ha='center')
    formula(ax, 4.1, 0.98, [(r'$r^4$', WHITE), (r'$=$', GREY), (r'$-\,a^x\,/\;b^y$', TEAL)], a * left * B.q(5, 0.10 * L, 0.8), size=30, gap=0.15)
    scene_sort(ax, t, B, a)


SORT = [(GOLD, 4), (BLUE, 5), (PURPLE, 4), (PINK, 6)]     # four primes of the sum with their multiplicities (schematic), one per line


def scene_sort(ax, t, B, a):
    """Beat 6: the primes of the sum are strung on the lines; the primes of the other two come in fours, and four become one."""
    if not B.on(6):
        return
    L = B.e(6) - B.s(6)
    r = 0.25
    g = 2.12 * r
    rows = [(r'$a^x$', 7.55, [(GREEN, 4), (mix(GREEN, WHITE, 0.45), 4)]), (r'$b^y$', 6.45, [(TEAL, 8)])]
    root = B.q(6, 0.78 * L, 1.1)
    for name, y, groups in rows:
        q = B.q(6, 0.2, 0.7)
        txt(ax, 1.25, y, name, a * q, size=36, ha='center')
        x = 2.3
        for c, m in groups:
            for i in range(m):
                hx = x + g * i
                home = x + g * (4 * (i // 4) + 1.5)
                bead(ax, lerp(hx, home, root), y, 0, lerp(r, 0.34, root), a * q, c=c, z=6 + i % 4 * 0.01)
            x += g * m + 0.25
        fee = B.q(6, 0.52 * L, 0.6) * (1 - B.q(6, 0.72 * L, 0.4))
        txt(ax, 7.55, y, 'fee?', a * fee, size=26, color=RED, ha='center')
        txt(ax, 7.55, y, 'free', a * B.q(6, 0.86 * L, 0.5), size=28, color=GREEN, ha='center')
    txt(ax, 1.25, 4.75, r'$c^z$', a * B.q(6, 0.3, 0.7), size=36, ha='center')
    formula(ax, 4.0, 1.5, [(r'$1-r^4$', WHITE), (r'$=$', GREY), (r'$c^z\,/\;b^y$', GOLD)], a * B.q(6, 0.14 * L, 0.8), size=32, gap=0.15)
    gx, gy, base = 11.7, 4.4, math.pi / 2
    x, y = 2.3, 4.95
    for k, (c, m) in enumerate(SORT):
        if k == 2:
            x, y = 2.3, 4.25
        f = B.q(6, (0.17 + 0.075 * k) * L, 1.2)
        d = base + (math.pi / 4) * k
        for i in range(m):
            tx, ty = gx + (0.95 + 0.50 * i) * math.cos(d), gy + (0.95 + 0.50 * i) * math.sin(d)
            fi = ease(1.4 * f - 0.4 * i / m)
            bead(ax, lerp(x + g * i, tx, fi), lerp(y, ty, fi) + 0.7 * math.sin(math.pi * fi), 0, r, a * B.q(6, 0.3, 0.7), c=c, z=8)
        x += g * m + 0.35
    txt(ax, 15.4, 0.95, 'schematic', a * B.q(6, 0.3, 0.7), size=14, color=DIM, ha='right')


# ------------------------------------------------------------------------------------------------ beats 7 to 9: the seesaw

UNIT = 1.18                                               # world height of one line's worth


def balance(ax, cx, cy, left, right, a, gain=0.55, width=9.4):
    """The seesaw with a stack on each pan; left, right = [(height in units, colour, text)]. It tilts by the difference of the two sums."""
    d = sum(b[0] for b in left) - sum(b[0] for b in right)
    th = max(-0.17, min(0.17, gain * d))
    ax.add_patch(mp.Polygon([(cx - 0.45, cy - 0.75), (cx + 0.45, cy - 0.75), (cx, cy)], closed=True, color=GREY, alpha=a))
    c, s = math.cos(th), math.sin(th)
    H = width / 2
    ax.plot([cx - H * c, cx + H * c], [cy + H * s, cy - H * s], color=WHITE, lw=5, alpha=a, solid_capstyle='round')
    for side, st in ((-1, left), (1, right)):
        x, y = cx + side * (H - 1.35) * c, cy - side * (H - 1.35) * s
        up = 0.05
        for h, col, lab in st:
            hh = h * UNIT
            if hh <= 0.002:
                continue
            pts = [(-0.95, up), (0.95, up), (0.95, up + hh), (-0.95, up + hh)]
            pts = [(x + p * c + q * s, y - p * s + q * c) for p, q in pts]
            ax.add_patch(mp.Polygon(pts, closed=True, fc=col, ec=BG, lw=1.6, alpha=0.9 * a, zorder=3))
            if lab and hh > 0.3:
                m = up + hh / 2
                ax.text(x + m * s, y + m * c, lab, color=BG, fontsize=20, ha='center', va='center', alpha=a, rotation=-math.degrees(th), zorder=4,
                        fontweight='bold')
            up += hh
    return th


def tipping_log10():
    """The size of the sum at which four lines, counted, outweigh two lines and the constant: J4 log T = log T / 2 + LOSS."""
    return LOSS / (J4 - 0.5) / math.log(10)


def scene_budget(ax, t, B):
    a = B.a(7, 0.8) * (1 - B.q(8, -0.35, 0.5))
    if a <= 0:
        return
    n, best, show = sample()
    L = B.e(7) - B.s(7)
    t0 = 0.26 * L
    w = (0.97 * L - t0) / (len(show) + 1.5)              # the last one stays longer
    u = max(0.0, (t - B.s(7) - t0) / w)
    k = min(len(show) - 1, int(u))
    f = min(1.0, u - k)
    A, Bb, g = show[k]
    prev = show[k - 1][2] if k else 0.0
    val = lerp(prev, g, ease(f / 0.4)) if u > 0 else 0.0
    h = 0.5 * math.log(A * A + Bb * Bb)
    bl = B.q(7, 0.6, 0.8)
    balance(ax, 8.0, 2.1, [(val, GOLD, '')], [(bl, TEAL, ''), (bl, TEAL, ''), (0.15 * bl, DIM, '')], a)
    txt(ax, 13.7, 4.6, "two lines'\nworth", a * bl, size=24, color=TEAL, ha='left')
    if u <= 0:
        return
    al = a * min(1, 5 * f) * (1 if k == len(show) - 1 else 1 - max(0.0, (f - 0.9) / 0.1))
    txt(ax, 0.8, 8.0, f'({A}, {Bb})', al, size=30, color=YELLOW, slide=0)
    x, r = 0.95, 0.31
    F = {}
    for nn, c in ((A - Bb, GOLD), (A + Bb, BLUE), (A * A + Bb * Bb, PURPLE)):
        for p in factor(nn):
            F.setdefault((p, c), 0)
            F[(p, c)] += 1
    X = 4.0
    for (p, c), m in F.items():
        rep = m > 1 and p != 2
        for _ in range(m):
            rr = r if len(str(p)) < 3 else 0.42 if len(str(p)) < 5 else 0.5
            bead(ax, X + rr, 8.0, p, rr, al * (1 if rep else 0.30), c=c if rep else GREY)
            X += 2.2 * rr
        X += 0.16
    txt(ax, 0.8, 7.2, 'only repeated odd primes count', a * B.q(7, t0 + 0.6, 0.7), size=22, color=GREY)
    if k == len(show) - 1:
        txt(ax, 8.0, 6.75, f'the best of {n:,} points', a * min(1, 4 * f), size=26, color=GOLD, ha='center')


def scene_tip(ax, t, B):
    a = B.a(8, 0.6) * (1 - B.q(9, 0.44 * (B.e(9) - B.s(9)), 0.8))
    if a <= 0:
        return
    txt(ax, 15.4, 0.95, 'schematic stacks', a * B.win(8, 8), size=16, color=GREY, ha='right', slide=0)
    L = B.e(8) - B.s(8)
    L8 = B.e(9) - B.s(9)
    # the size of the sum, as a power of ten: small at first, then swept through the tipping point
    size = keyed(t, [(B.s(8) + 0.80 * L, 9.0), (B.e(8) + 0.1, 40.0), (B.s(9) + 0.10 * L8, 40.0), (B.s(9) + 0.30 * L8, 12.0), (B.s(9) + 0.44 * L8, 60.0)])
    h = size * math.log(10) / 4
    slack = LOSS / h
    cols = (GOLD, BLUE, PURPLE, PINK)
    fall = [B.q(8, (0.42 + 0.075 * k) * L, 0.9) for k in range(4)]
    left = [(J4 * (1 if fall[k] > 0.98 else 0), cols[k], '') for k in range(4)]
    th = balance(ax, 8.0, 2.1, [b for b in left if b[0] > 0], [(1, TEAL, ''), (1, TEAL, ''), (slack, DIM, 'slack')], a, gain=1.6 if B.q(8, 0.78 * L, 0.1) > 0 else 0.55)
    # each line's worth: a stack of four equal beads of which the proof counts J4
    for k in range(4):
        ap = B.q(8, 0.25 + 0.35 * k, 0.6) * (1 - B.q(8, (0.42 + 0.075 * k) * L, 0.3))
        cut = B.q(8, 0.30 * L, 0.9)
        x = 2.0 + 1.75 * k
        y0, H = 5.6, UNIT * 1.75
        if ap > 0:
            for j in range(4):
                bead(ax, x, y0 + 0.28 + 0.58 * j, 0, 0.27, a * ap * (1 - 0.0 * cut), c=cols[k])
            hh = 2.32 * (1 - J4) * cut
            ax.add_patch(mp.Rectangle((x - 0.42, y0 + 2.32 - hh), 0.84, hh, color=BG, alpha=0.8 * a * ap, zorder=8, lw=0))
            ax.plot([x - 0.5, x + 0.5], [y0 + 2.32 - hh] * 2, color=WHITE, lw=2, alpha=a * ap * min(1, 3 * cut), zorder=9)
        f = fall[k]
        if 0 < f < 0.98:
            tx, ty = 8.0 - (4.7 - 1.35), 2.25 + UNIT * J4 * (sum(1 for q in range(k) if fall[q] > 0.98)) + 0.5
            xx, yy = lerp(x, tx, f), lerp(y0 + 0.6, ty, f ** 2)
            ax.add_patch(mp.Rectangle((xx - 0.95 * (0.45 + 0.55 * f), yy - UNIT * J4 / 2), 1.9 * (0.45 + 0.55 * f), UNIT * J4, fc=cols[k], ec=BG, alpha=0.9 * a, zorder=6))
    txt(ax, 9.3, 6.9, 'four lines, a little\nmore than half of each', a * B.q(8, 0.32 * L, 0.7) * (1 - B.q(8, 0.74 * L, 0.5)), size=26, color=WHITE)
    txt(ax, 13.7, 4.6, "two lines'\nworth", a, size=24, color=TEAL, ha='left')
    # the size axis with the tipping point
    ga = a * B.q(8, 0.76 * L, 0.7)
    if ga > 0:
        X = lambda s_: 1.6 + (s_ - 0) * 12.8 / 60
        tp = tipping_log10()
        s8 = B.q(9, 0.0, 1.2)
        ax.plot([X(0), X(60)], [7.15] * 2, color=GREY, lw=2, alpha=ga)
        ax.add_patch(mp.Rectangle((X(0), 7.03), X(min(size, tp)) - X(0), 0.24, color=TEAL, alpha=0.8 * ga, lw=0))
        if size > tp:
            ax.add_patch(mp.Rectangle((X(tp), 7.03), X(size) - X(tp), 0.24, color=RED, alpha=0.85 * ga, lw=0))
        ax.plot([X(tp)] * 2, [6.8, 7.5], color=YELLOW, lw=3, alpha=ga)
        glowdot(ax, X(size), 7.15, WHITE, ga, ms=12, zorder=6)
        txt(ax, X(0), 6.55, 'size of the sum', ga * (1 - s8), size=20, color=GREY)
        txt(ax, 0.5 * (X(0) + X(tp)), 7.85, 'checked by computer', ga * s8, size=24, color=TEAL, ha='center')
        txt(ax, 0.5 * (X(tp) + X(60)), 7.85, 'impossible', ga * s8, size=24, color=RED, ha='center')
        txt(ax, 14.4, 6.55, 'every exponent four or more', ga, size=18, color=GREY, ha='right')
        txt(ax, X(tp), 6.45, r'$2^{74}$', ga, size=26, color=YELLOW, ha='center')


def scene_hex(ax, t, B):
    L8 = B.e(9) - B.s(9)
    a = B.q(9, 0.50 * L8, 0.8) * (1 - B.q(10, -0.4, 0.6))
    if a <= 0:
        return
    hx = B.q(9, 0.58 * L8, 1.6)
    u = max(0.0, t - B.s(9) - 0.58 * L8 - 1.6)
    scene_roots(ax, t, a, 0.9 * u, hx, 9)
    txt(ax, 4.1, 8.1, 'six roots of one', a * hx, size=24, color=GOLD, ha='center')
    txt(ax, 11.7, 8.1, 'six lines of the hexagonal grid', a * hx, size=24, color=GOLD, ha='center')


# ------------------------------------------------------------------------------------------------------- beat 10: the digits

def digits(n, p, k):
    return [(n // p ** j) % p for j in range(k)][::-1]


def scene_digits(ax, t, B):
    a = B.a(10, 0.8)
    if a <= 0:
        return
    L = B.e(10) - B.s(10)
    for (x, y), k, s0, yc in (((A0, B0), 3, 0.06, 6.2), ((103, 22), 5, 0.40, 2.7)):
        ap = B.q(10, s0 * L, 0.8)
        da, db = digits(x, 3, 5), digits(y, 3, 5)
        same = 0
        while same < 5 and da[4 - same] == db[4 - same]:
            same += 1
        for j in range(5):
            X = 6.6 + 1.25 * j
            q = B.q(10, (s0 + 0.12) * L + 0.42 * (4 - j), 0.45) if j >= 5 - same else 0
            if q > 0:
                ax.add_patch(mp.FancyBboxPatch((X - 0.46, yc - 1.12), 0.92, 2.24, boxstyle='round,pad=0.02,rounding_size=0.16', fc=GOLD, ec='none', alpha=0.30 * a * ap * q))
            lead0 = [all(v == 0 for v in d[:j + 1]) and j < 4 for d in (da, db)]
            for d, dy, l0 in ((da, 0.58, lead0[0]), (db, -0.58, lead0[1])):
                txt(ax, X, yc + dy, str(d[j]), a * ap * (0.25 if l0 else 1), size=46, color=mix(WHITE, GOLD, q), ha='center', slide=0)
        for n_, dy in ((x, 0.58), (y, -0.58)):
            txt(ax, 4.4, yc + dy, str(n_), a * ap, size=38, color=YELLOW, ha='right')
            txt(ax, 5.1, yc + dy, '=', a * ap, size=30, color=GREY, ha='center')
        for j in range(same):                               # the pin's depth: one bead per digit of agreement
            q = B.q(10, (s0 + 0.12) * L + 0.42 * j, 0.45)
            bead(ax, 13.6 + 0.0 * j, yc - 0.95 + 0.62 * j, 3, 0.29, a * ap * q)


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - B.q(1, -0.3, 0.6)))
    scene_suspect(ax, t, B)
    scene_plane(ax, t, B)
    scene_torus(ax, t, B)
    scene_two(ax, t, B)
    scene_grid(ax, t, B)
    scene_budget(ax, t, B)
    scene_tip(ax, t, B)
    scene_hex(ax, t, B)
    scene_digits(ax, t, B)
    for x in fig.axes:
        x.set_xlim(0, 16)
        x.set_ylim(0, 9)
