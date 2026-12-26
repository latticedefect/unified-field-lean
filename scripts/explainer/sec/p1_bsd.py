"""Points on a curve: chord and tangent, then the original experiment of Birch and Swinnerton-Dyer.

The idea: solutions in fractions are a global thing, hard to exhaust. Reduce them modulo a prime and each one leaves a shadow on a small
grid, where counting is easy. A curve with more independent points looks crowded at prime after prime, so the product of (points over
prime) climbs, and its slope on Birch and Swinnerton-Dyer's own axes is the rank. The viewer should leave with: a fact about the whole
curve can be read one prime at a time, and the flatness of one function at its centre is the same number.

The four curves are the ones of smallest conductor with rank 0, 1, 2, 3, all of the shape y^2 + y = a cubic:
11a3 (x^3 - x^2), 37a1 (x^3 - x), 389a1 (x^3 + x^2 - 2x), 5077a1 (x^3 - 7x + 6).

Claims:
- a line through two fraction points of a cubic with whole coefficients meets it a third time in a fraction point -> classical (the sum of
  the three roots is rational); the points 4P = (2, -3), 5P = (1/4, -5/8) of 37a1 are computed here from that rule
- the number of digits of the n-th multiple grows like n^2 -> classical (the canonical height is a quadratic form); in the tree
  `RH.MordellWeil.canon` (Alpoge's height), its zeros are the torsion points; the digits drawn are the numerators of x(nP), n = 1..36,
  computed by Sage, and the outline is height(P) n^2 / log 10
- the rank is the number of independent starting points, points of finite order (the handful) set aside; finitely many build everything ->
  Mordell-Weil,
  `WeierstrassCurve.Affine.fg_point_of_numberField` (Vendor/Whole/Dec19/MordellWeil/Stoll)
- 11a3 has four fraction points and the point at infinity, nothing else; ranks 0, 1, 2, 3 -> computed (Sage)
- every fraction point leaves a shadow modulo a prime (its reduction) -> classical; on the grid of 5 all solutions drawn are shadows of the
  whole-number points drawn, checked by `shadows` below
- the slope of log(product of N_p/p over p <= X) against log log X is about the rank -> the experiment of Birch and Swinnerton-Dyer (1965),
  recomputed here for p < 10^6. As a limit law it is NOT what is proved (it would also need more than the rank statement); on screen the
  dashed guides have slopes exactly 0, 1, 2, 3 and the voice says "about"
- the order of vanishing of L(E, s) at the centre is the rank, for every elliptic curve over Q ->
  `RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank` (Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean:44, 49), from
  `WeierstrassCurve.Affine.Rat.weakBSD` (Ports/OpenaiErh/OAI/NumberTheory/BSD/WeakBSD.lean)
- the rank is a residue of the counts at the primes ("read one prime at a time") -> `rank_density_curve_unconditional` (same file :55)
- flipping about the centre keeps the function or changes its sign, and the sign is (-1)^rank -> `sign_eq_neg_one_pow_rank`
  (WeakBSDApplied.lean:188); drawn: the completed function on the real axis, computed (Sage, Dokchitser), scaled to 1 at the right edge
- the size of the first nonzero coefficient is predicted by the full formula, whose proof is open in general -> not claimed by the source (paper, section 1)
Changed from the last cut: the counting experiment is now the centre of the section (it was missing); the L-function is shown as the same
number read as flatness, on the completed function so the mirror is visible; "that is now proved" now says which part.
"""
from kit import *

TITLE = 'Points on a curve'
BEATS = [
    "Here's another equation, and its curve. Of all the points on it, how many have fractions for coordinates?",
    ("Start with two that do. The line through them meets the curve a third time, and two fractions leave the third no choice: it's a "
     "fraction too. Flip it over, and go again.", 0.6),
    ("The points keep coming, but they take more and more digits to write. The digits grow like the square of the step.", 1.2),
    ("On some curves you run dry after a handful. On others, apart from a handful like that, one starting point builds everything, or you "
     "need two, or three, or more. "
     "That number is the rank.", 0.8),
    ("In the nineteen sixties, Birch and Swinnerton-Dyer tried something easier. Wrap the numbers around a clock with a prime number of "
     "hours. Every fraction point leaves a shadow on the clock.", 0.6),
    ("So a curve with many of them should look crowded, at one prime after another.", 1.0),
    ("Divide each count by its prime, and multiply as you go. Four curves, and four slopes. Each slope is about the rank.", 2.0),
    ("One function gathers all of those counts, and at its centre the rank is how flat it lies. Rank zero misses the axis. "
     "One crosses it. Two touches and turns back. Three flattens as it passes through.", 0.6),
    ("That these two numbers always agree is the part of the conjecture that's now proved, and checked by machine. They also predicted how "
     "steep that first bend is, and that part is still open in general."),
    ("So a fact about the whole curve can be read one place at a time. Physics does the same.", 0.8),
]

RANK = ['#8b93a5', '#8fc7c0', '#e8b04a', '#ff8f45']                     # rank 0, 1, 2, 3: from cool to warm
CURVES = [('11a3', (0, -1, 0, 0)), ('37a1', (0, 0, -1, 0)), ('389a1', (0, 1, -2, 0)), ('5077a1', (0, 0, -7, 6))]
EQ = [r'$y^2+y=x^3-x^2$', r'$y^2+y=x^3-x$', r'$y^2+y=x^3+x^2-2x$', r'$y^2+y=x^3-7x+6$']
CUB = [np.array([1.0, a2, a4, a6]) for _, (_, a2, a4, a6) in CURVES]      # y^2 + y = x^3 + a2 x^2 + a4 x + a6
GEN = [[], [(0, 0)], [(-1, 1), (0, 0)], [(-2, 3), (-1, 3), (0, 2)]]        # independent starting points of each


# ------------------------------------------------------------------------------------------------------------- the data

def prepare(work):
    out = data_path(work, 'p1_bsd.npz')
    if os.path.exists(out):
        return
    from sage.all import EllipticCurve, prime_range, cartesian_product_iterator
    d = {}
    X = 10 ** 6
    ps = prime_range(X)
    lp = np.log(np.array(ps, float))
    keep = np.unique(np.concatenate([np.arange(0, 400), np.geomspace(400, len(ps) - 1, 1500).astype(int)]))
    d['X'] = np.log(lp[keep])
    for k, (lab, _) in enumerate(CURVES):
        E = EllipticCurve(lab)
        assert E.ainvs()[0] == 0 and E.ainvs()[2] == 1 and E.rank() == k
        N, a = E.conductor(), E.aplist(X)
        num = np.array([int(p + 1 - q) if N % p else int(p - q) for p, q in zip(ps, a)], float)   # a bad prime: its nonsingular points
        d[f'Y{k}'] = np.cumsum(np.log(num) - lp)[keep]
        d[f'N{k}'] = np.array([int(p + 1 - q) for p, q in zip(ps[:15], a)])
        # fraction points of small height, as (x, y, height), nearest first
        pts = set()
        if k == 0:
            pts = {(float(T.xy()[0]), float(T.xy()[1]), 0.0) for T in E.torsion_points() if T != 0}
        else:
            G = [E(*g) for g in GEN[k]]
            r = {1: 16, 2: 5, 3: 3}[k]
            for c in cartesian_product_iterator([range(-r, r + 1)] * k):
                P = sum((ci * g for ci, g in zip(c, G)), E(0))
                if P != 0:
                    x, y = P.xy()
                    if abs(x) < 60:
                        pts.add((float(x), float(y), float(P.height())))
        d[f'P{k}'] = np.array(sorted(pts, key=lambda q: q[2]))
        # the completed function on the real axis about the centre
        L = E.lseries().dokchitser()
        u = np.linspace(-0.8, 0.8, 161)
        v = [float(N) ** ((1 + x) / 2) * (2 * math.pi) ** (-(1 + x)) * math.gamma(1 + x) * float(L(1 + x)) for x in u]
        d['u'], d[f'L{k}'] = u, np.array(v) / v[-1]
    E = EllipticCurve('37a1')
    P = E(0, 0)
    d['mult'] = np.array([[float(c) for c in (n * P).xy()] for n in range(1, 37)])
    d['digits'] = np.array([str(abs((n * P).xy()[0].numerator())) for n in range(1, 37)])
    d['h37'] = float(P.height())
    np.savez(out, **d)


@lru_cache(maxsize=None)
def D():
    z = np.load(data_path(workdir(), 'p1_bsd.npz'))
    return {k: z[k] for k in z.files}


@lru_cache(maxsize=None)
def branches(k, top=9.0):
    """The real pieces of curve k as polylines: an oval if there is one, and the open branch."""
    c = CUB[k].copy()
    c[3] += 0.25                                                          # (y + 1/2)^2 = cubic + 1/4
    r = np.roots(c)
    r = np.sort(r[np.abs(r.imag) < 1e-9].real)
    f = lambda x: np.sqrt(np.clip(np.polyval(c, x), 0, None))
    out = []
    if len(r) == 3:
        th = np.linspace(0, 2 * math.pi, 241)
        x = (r[0] + r[1]) / 2 - (r[1] - r[0]) / 2 * np.cos(th)
        out.append((x, -0.5 + np.sign(np.sin(th)) * f(x)))
    u = np.linspace(-1.9, 1.9, 401)
    x = r[-1] + u ** 2
    y = -0.5 + np.sign(u) * f(x)
    ok = np.abs(y + 0.5) < top
    out.append((x[ok], y[ok]))
    return out


def solutions(k, p):
    """The points of curve k modulo p, as an array of (x, y)."""
    x, y = np.meshgrid(np.arange(p), np.arange(p))
    c = CUB[k].astype(int)
    m = (y * y + y - (c[0] * x ** 3 + c[1] * x ** 2 + c[2] * x + c[3])) % p == 0
    return np.column_stack([x[m], y[m]])


def whole(k, lo=-4, hi=5):
    """The whole-number points of curve k with lo <= x < hi."""
    out = []
    for x in range(lo, hi):
        v = int(np.polyval(CUB[k].astype(int), x))
        out += [(x, y) for y in range(-12, 12) if y * y + y == v]
    return out


# ---------------------------------------------------------------------------------------------------------------- pieces

def put(T, x, y):
    cx, cy, sx, sy = T
    return cx + sx * np.asarray(x, float), cy + sy * np.asarray(y, float)


def curve(ax, k, T, color, a=1.0, lw=3.0, frac=1.0, lo=0.75, hi=8.3, halo=3, left=0.2, right=15.8):
    for x, y in branches(k):
        X, Y = put(T, x, y)
        X, Y = partial(X, Y, frac)
        Y = np.where((Y < lo) | (Y > hi) | (X < left) | (X > right), np.nan, Y)
        glow(ax, X, Y, color, a, lw=lw, r=halo)


def flip(ax, x, y0, y1, a, color=YELLOW, rad=0.55, lw=2.4):
    """The flip: always the same curved double arrow."""
    if a > 0:
        ax.add_patch(mp.FancyArrowPatch((x, y0), (x, y1), arrowstyle='<|-|>', mutation_scale=15, lw=lw, color=color, alpha=min(1, a),
                                        connectionstyle=f'arc3,rad={rad}', shrinkA=9, shrinkB=9, zorder=6))


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, 'points on a curve', B.a(0, 0.8) * (1 - B.a(1, 0.8)))
    if t < B.e(2) + 0.9:
        chords(ax, t, B)
    if t > B.s(3) - 0.1 and t < B.s(4) + 1.2:
        four(ax, t, B)
    if t > B.s(4) and t < B.s(6) + 1.6:
        clocks(ax, t, B)
    if t > B.s(6) and t < B.s(7):
        stack(ax, B)
    if t > B.s(6) and t < B.s(8) + 0.2:
        fan(ax, t, B)
    if t > B.s(8) and t < B.s(9) + 0.9:
        agree(ax, t, B)
    if t > B.s(9):
        handover(ax, t, B)


# ---------------------------------------------------------------------------------------------- beats 0 to 2: the cascade

BIG, SIDE = (6.75, 4.75, 2.6, 0.93), (3.35, 4.75, 1.72, 0.86)
SLOT = [(2.2 + 3.87 * k, 5.3) for k in range(4)]
SMALL = [(-0.55, 1.05, 0.50), (-0.75, 0.98, 0.50), (-0.25, 0.74, 0.46), (-0.32, 0.46, 0.36)]


def slot(k):
    x0, sx, sy = SMALL[k]
    return (SLOT[k][0] + x0, SLOT[k][1] + 0.5 * sy, sx, sy)


def chord_step(ax, T, A, C, u, first=False):
    """One step of the rule: the line through A and C, its third point, and the flip. u in 0..1."""
    (xa, ya), (xc, yc) = A, C
    m = (yc - ya) / (xc - xa)
    x3 = m * m - xa - xc                                                 # 37a1 has no x^2 term: the roots add up to m^2
    y3 = ya + m * (x3 - xa)
    lo, hi = min(xa, xc, x3) - 0.35, max(xa, xc, x3) + 0.35
    s = ease(u / 0.35)
    mid = xa
    X = np.array([mid + (lo - mid) * s, mid + (hi - mid) * s])
    fade = 1 - 0.75 * ease((u - 0.85) / 0.15)
    px, py = put(T, X, ya + m * (X - xa))
    glow(ax, px, py, WHITE, 0.9 * fade, lw=2.0, r=2, zorder=2)
    a3 = ease((u - 0.38) / 0.12)
    qx, qy = put(T, x3, y3)
    glowdot(ax, qx, qy, WHITE, a3 * (1 - 0.6 * ease((u - 0.8) / 0.2)), ms=11)
    a4 = ease((u - 0.60) / 0.14)
    rx, ry = put(T, x3, -1 - y3)
    ax.plot([put(T, -1.75, 0)[0], put(T, 2.95, 0)[0]], [put(T, 0, -0.5)[1]] * 2, color=YELLOW, lw=1.4, ls=(0, (6, 5)),
            alpha=0.55 * a4 * fade, zorder=1)
    flip(ax, float(qx), float(qy), float(ry), a4 * fade, rad=0.45 if ry < qy else -0.45)
    glowdot(ax, rx, ry, GOLD, ease((u - 0.74) / 0.12), ms=13)
    return x3, y3


def chords(ax, t, B):
    d = D()
    mult = d['mult']
    out = 1 - B.a(3, 0.8)
    T = keyed(t, [(B.s(2) - 0.4, BIG), (B.s(2) + 1.2, SIDE), (B.s(3), SIDE), (B.s(3) + 1.2, slot(1))])
    curve(ax, 1, T, BLUE if t < B.s(3) else mix(BLUE, RANK[1], B.a(3, 1.0)), 1.0 if t < B.s(3) + 0.8 else 1 - B.q(3, 0.8, 0.4),
          lw=lerp(3.6, 2.4, B.q(3, 0, 1.2)), frac=B.q(0, 0.2, 2.6))
    txt(ax, *map(float, put(T, 0.55, 2.7)), EQ[1], B.q(0, 1.6, 0.8) * (1 - B.q(1, 0, 0.8)), size=30, color=BLUE, ha='center')
    P, P3, P4, P5 = mult[0], mult[2], mult[3], mult[4]
    # the question: points flicker on and off along the curve
    if t < B.s(1) + 0.5:
        rng = np.random.default_rng(4)
        c = [0, 2, 3, 4, 6, 7, 8, 10, 13]
        for i, n in enumerate(c):
            x, y = put(T, *mult[n])
            on = B.q(0, 2.6 + 0.32 * i, 0.4) * (1 - 0.0 if n in (0, 2) else 1 - B.q(1, -0.7, 0.6))
            if 0.8 < y < 8.2 and x < 15.4:
                glowdot(ax, x, y, GOLD, on * (0.75 + 0.25 * math.sin(3 * t + rng.uniform(0, 6))), ms=11)
    if t > B.s(1) - 0.1:
        for q in (P, P3):
            glowdot(ax, *put(T, *q), GOLD, 1.0 if t < B.s(3) else out, ms=13)
    L1 = B.e(1) - B.s(1)
    s1 = 0.62 * L1
    u1, u2 = (B.u(1) - 0.4) / s1, (B.u(1) - 0.4 - s1) / (L1 - s1 - 0.6)
    lab = 1 - B.q(2, 0, 0.5)
    if B.on(1):
        if u1 < 1.0:
            chord_step(ax, T, P, P3, max(0, u1))
        if u1 > 0.5:
            gx, gy = map(float, put(T, 2, 2))
            txt(ax, gx + 0.35, gy + 0.05, r'$(2,\,2)$', ease((u1 - 0.42) / 0.1) * (1 - ease((u2 - 0.1) / 0.2)) * lab, size=26)
        for q, s, dx in ((P, r'$(0,\,0)$', 0.3), (P3, r'$(-1,\,-1)$', -2.15)):
            x, y = map(float, put(T, *q))
            txt(ax, x + dx, y + (0.32 if dx > 0 else -0.35), s, B.q(1, 0.1, 0.5) * lab, size=26, color=GOLD)
        if u1 >= 1.0:
            glowdot(ax, *put(T, *P4), GOLD, 1.0 if t < B.s(3) else out, ms=13)
            chord_step(ax, T, P, P4, min(1, max(0, u2))) if t < B.s(2) + 0.2 else None
        x, y = map(float, put(T, *P5))
        txt(ax, x - 0.55, y - 0.95, r'$\left(\frac{1}{4},\,-\frac{5}{8}\right)$', ease((u2 - 0.8) / 0.12) * lab, size=34, color=GOLD, ha='center')
    if t > B.s(2):
        n0, nmax = 5, 36
        prog = n0 + (nmax - n0) * ease_lin((B.u(2) - 0.5) / (B.e(2) - B.s(2) - 2.0))
        for n in range(1, int(prog) + 1):
            x, y = put(T, *mult[n - 1])
            new = max(0.0, 1 - (prog - n) / 2.5) if n > n0 else 0
            if 0.8 < y < 8.25 and x < 7.9:
                glowdot(ax, x, y, mix(GOLD, WHITE, new), out, ms=8 + 7 * new, r=2)
                if 0.02 < new and n > n0 and abs(mult[n - 2][1]) < 6:
                    a, b = put(T, *mult[0]), put(T, mult[n - 1][0], -1 - mult[n - 1][1])
                    if 0.8 < b[1] < 8.2 and b[0] < 7.9:
                        ax.plot([a[0], b[0]], [a[1], b[1]], color=WHITE, lw=1.2, alpha=0.5 * new * out, zorder=1)
        # the digits of the n-th point, one row for each
        cx, y0, dy = 11.6, 7.95, 0.196
        for n in range(1, int(prog) + 1):
            ax.text(cx, y0 - dy * n, str(d['digits'][n - 1]), color=mix(GOLD, WHITE, max(0, 1 - (prog - n) / 2.5)), fontsize=10.6,
                    family='DejaVu Sans Mono', ha='center', va='center', alpha=out * B.q(2, 0.3, 0.6))
        nn = np.linspace(0, prog, 120)
        w = 0.5 * 0.1165 * (float(d['h37']) * nn ** 2 / math.log(10) + 1.6)
        for sg in (-1, 1):
            glow(ax, cx + sg * w, y0 - dy * nn, YELLOW, 0.85 * out * B.q(2, 2.5, 1.2), lw=2.2, r=2)
        txt(ax, cx, 8.3, 'the tops of the fractions, one row each', out * B.q(2, 0.6, 0.8), size=20, color=GREY, ha='center')


def ease_lin(x):
    return min(1.0, max(0.0, x))


# ------------------------------------------------------------------------------------------------- beat 3: four curves

def four(ax, t, B):
    d = D()
    out = 1 - B.q(4, 0, 0.9)
    L = B.e(3) - B.s(3)
    start = [0.08, 0.43, 0.60, 0.66]                                     # when the voice reaches each curve
    for k in range(4):
        T = slot(k)
        gone = out if k in (1, 2) else float(not B.on(4))                # curves 0 and 3 are handed to the clocks
        a = B.q(3, 0.3 + 0.25 * k, 0.8) * gone
        if k == 1:
            a = B.q(3, 0.8, 0.4) * gone
        curve(ax, k, T, RANK[k], a if k in (1, 2) or not B.on(4) else 0, lw=2.4, lo=2.6, hi=8.2, halo=2, left=SLOT[k][0] - 1.9, right=SLOT[k][0] + 1.72)
        P = d[f'P{k}']
        x, y = put(T, P[:, 0], P[:, 1])
        ok = (y > 2.6) & (y < 8.2) & (x < SLOT[k][0] + 1.72)
        gone = max(gone, 1 - B.q(4, 0, 0.35))
        x, y = x[ok], y[ok]
        prog = ease_lin((B.u(3) / L - start[k]) / 0.24)
        m = {0: 4, 1: 26, 2: 40, 3: 60}[k]
        for i in range(min(m, len(x))):
            f = ease_lin(prog * min(m, len(x)) - i)
            if k == 1:
                f = max(f, B.q(3, 0.8, 0.5))
            glowdot(ax, x[i], y[i], WHITE if f < 0.99 else GOLD, f * gone, ms=6.5, r=1)
        gen = GEN[k]
        for i, g in enumerate(gen):
            gx, gy = put(T, *g)
            f = ease_lin(prog * 6 - i)
            ax.plot([gx], [gy], 'o', ms=17, mfc='none', mec=WHITE, mew=2.2, alpha=f * gone, zorder=7)
            glowdot(ax, SLOT[k][0] - 0.28 * (len(gen) - 1) + 0.56 * i, 1.28, GOLD, f * out, ms=13)
        if k == 0:
            txt(ax, SLOT[0][0], 1.28, 'a handful, then nothing', prog * out, size=20, color=GREY, ha='center')
    if B.u(3) > 0.80 * L:
        a = ease((B.u(3) - 0.80 * L) / 0.7) * out
        for k in range(4):
            ax.text(SLOT[k][0], 2.05, f'rank {k}', color=RANK[k], fontsize=30, ha='center', va='center', alpha=a)


# --------------------------------------------------------------------------------------- beats 4 and 5: clocks and shadows

CELL = 0.80
HOME = {0: (2.3, 2.75), 3: (10.4, 2.75)}                                  # lower left corner of each clock grid, 5 cells wide
PR = [5, 7, 13, 17, 19, 23, 29]


def clocks(ax, t, B):
    out = 1 - B.q(6, 0.0, 1.2)
    L = B.e(4) - B.s(4)
    fx, fy = ease((B.u(4) / L - 0.40) / 0.18), ease((B.u(4) / L - 0.60) / 0.18)      # the plane folds onto one box: columns, then rows
    fold = fy
    if B.on(5) or t > B.s(5) - 0.01:
        march(ax, t, B, out)
        return
    for k in (0, 3):
        x0, y0 = HOME[k]
        w = 5 * CELL
        T1 = (x0 + CELL / 2, y0 + CELL / 2, CELL, CELL)                  # whole numbers sit in the middle of their cells
        zoom = B.q(4, 0.2, 1.8)
        T = tuple(lerp(p, q, zoom) for p, q in zip(slot(k), (T1[0], T1[1], CELL, CELL)))
        a = 1.0
        # the curve itself fades once the points are lifted off it
        curve(ax, k, T, RANK[k], a * (1 - 0.75 * zoom) * (1 - fx), lw=2.4, lo=lerp(2.6, 0.9, zoom), hi=lerp(8.2, 7.75, zoom), halo=1,
              left=0.3 if k == 0 else 7.95, right=lerp(SLOT[k][0] + 1.72, 7.6 if k == 0 else 15.7, zoom))
        g = B.q(4, 1.4, 1.2)
        cols = [mix(RANK[k], BG, 0.80), mix(RANK[k], BG, 0.88)]
        # the plane cut into boxes five by five, all sliding onto the box at the origin
        for i in range(-1, 2):
            for j in range(-2, 2):
                hx, hy = x0 + i * w * (1 - fx), y0 + j * w * (1 - fy)
                vis = 1.0 if (i, j) == (0, 0) else 0.75 * ((1 - ease((fx - 0.8) / 0.2)) if i else 1.0) * ((1 - ease((fy - 0.8) / 0.2)) if j else 1.0)
                x1, x2, y1, y2 = max(hx, 0.3 if k == 0 else 8.1), min(hx + w, 7.6 if k == 0 else 15.7), max(hy, 0.9), min(hy + w, 7.75)
                if x2 > x1 and y2 > y1:
                    ax.add_patch(mp.Rectangle((x1, y1), x2 - x1, y2 - y1, fc=cols[(i + j) % 2], ec=RANK[k], lw=1.6, alpha=g * vis, zorder=0.5))
        for m in range(1, 5):
            ax.plot([x0 + m * CELL] * 2, [y0, y0 + w], color=RANK[k], lw=0.8, alpha=0.35 * g, zorder=0.6)
            ax.plot([x0, x0 + w], [y0 + m * CELL] * 2, color=RANK[k], lw=0.8, alpha=0.35 * g, zorder=0.6)
        for (x, y) in whole(k):
            tx, ty = x // 5, y // 5
            X, Y = T[0] + T[2] * x - fx * tx * w * zoom, T[1] + T[3] * y - fy * ty * w * zoom
            if (0.3 if k == 0 else 7.9) < X < (7.6 if k == 0 else 15.7) and 0.9 < Y < 7.9:
                glowdot(ax, X, Y, GOLD, 1, ms=lerp(8, 17, zoom), r=2)
        for m in range(5):
            ax.text(x0 + (m + 0.5) * CELL, y0 - 0.32, str(m), color=GREY, fontsize=20, ha='center', va='center', alpha=ease((fold - 0.85) / 0.15))
            ax.text(x0 - 0.32, y0 + (m + 0.5) * CELL, str(m), color=GREY, fontsize=20, ha='center', va='center', alpha=ease((fold - 0.85) / 0.15))
        ax.text(x0 + w / 2, 8.2, ('rank 0', '', '', 'rank 3')[k], color=RANK[k], fontsize=28, ha='center', va='center', alpha=B.q(4, 1.2, 0.8))


def stack(ax, B):
    """The bars of beat 5 slide onto the axes of the product and stand on one another: adding heights is multiplying ratios."""
    d = D()
    u, gone = B.q(6, 0.0, 1.5), 1 - B.q(6, 1.9, 1.2)
    ps = np.array([2, 3, 5, 7, 11, 13, 17, 19, 23, 29])
    for k in (0, 3):
        x0, w = HOME[k][0], 5 * CELL
        Y = np.concatenate([[0], d[f'Y{k}'][:len(ps)]])
        for j, p in enumerate(ps):
            X1, W1 = FX(math.log(math.log(p))) - 0.09, 0.18
            y1, h1 = FY(Y[j]), FY(Y[j + 1]) - FY(Y[j])
            if p in PR:
                r = math.log(d[f'N{k}'][j] / p) * 1.05 * 1.75
                X0, W0, a = x0 + (PR.index(p) + 0.5) * w / len(PR) - 0.21, 0.42, gone
                y0, h0 = 1.75, r
            else:
                X0, W0, y0, h0, a = X1, W1, y1, h1, gone * B.q(6, 0.8, 0.7)
            y, h = lerp(y0, y1, u), lerp(h0, h1, u)
            ax.add_patch(mp.Rectangle((lerp(X0, X1, u), y + min(0, h)), lerp(W0, W1, u), abs(h), color=RANK[k], alpha=a, zorder=3))


def march(ax, t, B, out):
    """The two grids prime after prime, and the ratios (points over prime) as bars above or below one."""
    d = D()
    L = B.e(5) - B.s(5)
    f = min(len(PR) - 1e-6, max(0.0, (B.u(5) - 0.6) / (L - 0.9)) * len(PR))
    i = int(f)
    up = B.q(5, 0.0, 1.0)                                                # the grids rise to make room for the bars
    for k in (0, 3):
        x0, y0 = HOME[k]
        w = 5 * CELL
        y0 = lerp(y0, 3.8, up)
        p = PR[i]
        c = w / p
        a = out
        ax.add_patch(mp.Rectangle((x0, y0), w, w, fc=mix(RANK[k], BG, 0.88), ec=RANK[k], lw=1.6, alpha=a, zorder=0.5))
        for m in range(1, p):
            ax.plot([x0 + m * c] * 2, [y0, y0 + w], color=RANK[k], lw=0.7, alpha=0.3 * a, zorder=0.6)
            ax.plot([x0, x0 + w], [y0 + m * c] * 2, color=RANK[k], lw=0.7, alpha=0.3 * a, zorder=0.6)
        for x, y in solutions(k, p):
            glowdot(ax, x0 + (x + 0.5) * c, y0 + (y + 0.5) * c, GOLD, a, ms=max(5.5, 17 * 5 / p), r=2)
        ax.text(x0 + w / 2, 8.2, ('rank 0', '', '', 'rank 3')[k], color=RANK[k], fontsize=28, ha='center',
                va='center', alpha=a)
        # bars: points over prime, against one
        by, h = 1.75, 1.05
        ax.plot([x0 - 0.2, x0 + w + 0.2], [by, by], color=WHITE, lw=1.6, alpha=0.8 * up * a)
        for j in range(i + 1 if not B.on(6) else 0):                     # from beat 6 on `stack` carries them
            pi = PR[j]
            n = d[f'N{k}'][[2, 3, 5, 7, 11, 13, 17, 19, 23, 29].index(pi)]
            r = math.log(n / pi) * h * 1.75
            gr = ease((f - j) / 0.5)
            bx = x0 + (j + 0.5) * w / len(PR)
            ax.add_patch(mp.Rectangle((bx - 0.21, by + min(0, r * gr)), 0.42, abs(r) * gr, color=RANK[k], alpha=a, zorder=3))
            ax.text(bx, 1.0, str(pi), color=GREY, fontsize=18, ha='center', va='center', alpha=a * gr)
    ax.text(8.35, lerp(5.2, 5.9, up), str(PR[i]), color=WHITE, fontsize=44, ha='center', va='center', alpha=out * up)
    ax.text(8.35, lerp(5.2, 5.9, up) - 0.75, 'hours', color=GREY, fontsize=22, ha='center', va='center', alpha=out * up)
    txt(ax, 8.35, 1.75, 'points,\nand one at infinity,\n÷ prime', up * out, size=20, color=GREY, ha='center')


# ---------------------------------------------------------------------------------- beats 6 and 7: the fan, then the flatness

FX = lambda x: 2.0 + (x + 0.45) * 3.55                                   # log log p -> screen
FY = lambda y: 1.55 + y * 0.655                                          # log product -> screen


def target(k):
    """The completed L-function near the centre, on screen."""
    d = D()
    return 8.0 + d['u'] * 7.6, 3.15 + 3.6 * d[f'L{k}']


def fan(ax, t, B):
    d = D()
    L6 = B.e(6) - B.s(6)
    sweep = ease_lin((B.u(6) - 1.5) / (0.55 * L6))
    xm = d['X'][-1]
    head = d['X'][0] + (xm - d['X'][0]) * ease(sweep)
    morphing = B.q(7, 0.0, 1.8)
    a = B.q(6, 0.5, 0.8)
    ax6 = a * (1 - B.q(7, 0, 0.7))
    ax.plot([FX(-0.42), FX(xm) + 0.2], [FY(0)] * 2, color=GREY, lw=1.6, alpha=0.8 * ax6)
    for v, s in ((2, '2'), (10, '10'), (100, '100'), (1e4, r'$10^4$'), (1e6, r'$10^6$')):
        xx = FX(math.log(math.log(v)))
        ax.plot([xx] * 2, [FY(0) - 0.08, FY(0) + 0.08], color=GREY, lw=1.4, alpha=ax6)
        ax.text(xx, FY(0) - 0.37, s, color=GREY, fontsize=18, ha='center', va='center', alpha=ax6)
    ax.text(0.75, FY(4.9), 'the product so far', color=GREY, fontsize=20, rotation=90, ha='center', va='center', alpha=ax6)
    for v in (10, 100, 1000, 10000):
        yy = FY(math.log(v))
        ax.plot([FX(-0.42), FX(xm)], [yy, yy], color=GREY, lw=0.7, alpha=0.18 * ax6)
        ax.text(FX(-0.42) - 0.1, yy, f'{v:,}', color=GREY, fontsize=18, ha='right', va='center', alpha=0.9 * ax6)
    hi = [0, 0, 0, 0]
    L7 = B.e(7) - B.s(7)
    say = [0.40, 0.53, 0.63, 0.79, 1.01]                                 # when the voice reaches each rank in beat 7
    if B.on(7):
        z = B.u(7) / L7
        hi = [ease((z - say[k]) / 0.025) * (1 - ease((z - say[k + 1] + 0.027) / 0.025)) for k in range(4)]
        any_ = max(hi)
        c = B.q(7, 1.0, 1.0)
        ax.plot([1.2, 14.8], [3.15] * 2, color=GREY, lw=1.6, alpha=0.8 * c)
        glow(ax, [8, 8], [0.95, 8.0], YELLOW, 0.65 * c, lw=1.8, r=2, zorder=1)
        txt(ax, 8.15, 8.15, 'the centre', c, size=22, color=YELLOW)
    for k in range(4):
        y = d[f'Y{k}']
        n = int(np.searchsorted(d['X'], head, side='right'))
        px, py = FX(d['X'][:n]), FY(y[:n])
        if morphing > 0:
            qx, qy = target(k)
            px, py = morph((px, py), (qx, qy), (B.t - B.s(7)) / 1.8)
        dim = 1.0 if not B.on(7) or max(hi) == 0 else 0.28 + 0.72 * max(hi[k], 0)
        glow(ax, px, py, RANK[k], (a if n > 1 else 0) * dim, lw=3.4 + 1.6 * hi[k], r=2 + int(hi[k] > 0.5), zorder=4 + hi[k])
        if morphing == 0 and sweep > 0:
            glowdot(ax, px[-1], py[-1], RANK[k], a, ms=11)
        # a straight guide whose slope is exactly the rank, through the tail
        tail = d['X'] > math.log(math.log(2000))
        b = np.mean(y[tail] - k * d['X'][tail])
        g = B.q(6, 0.70 * L6, 0.9) * (1 - B.q(7, 0, 0.5))
        if g > 0:
            xs = np.array([max(0.62, (0.15 - b) / k if k else 0.6), xm + 0.12])
            ax.plot(FX(xs), FY(b + k * xs), color=WHITE, lw=1.8, ls=(0, (5, 5)), alpha=0.75 * g, zorder=6)
            txt(ax, FX(xm) + 0.42, FY(b + k * (xm + 0.12)), f'slope {k}', g, size=26, color=RANK[k])
        if hi[k] > 0:
            words = ['misses', 'crosses', 'touches, turns back', 'flattens, passes through'][k]
            cy = 3.15 + 3.6 * d[f'L{k}'][80]
            ax.plot([8], [cy], 'o', ms=20, mfc='none', mec=WHITE, mew=2.5, alpha=hi[k], zorder=8)
            txt(ax, 8.4, cy - 0.62 if k else cy + 0.6, words, hi[k], size=28, color=RANK[k])
            txt(ax, 2.0, 7.4, f'rank {k}', hi[k], size=40, color=RANK[k])


# ------------------------------------------------------------------------------------------------------- beat 8: the two agree

def agree(ax, t, B):
    d = D()
    out = 1 - B.q(9, 0, 0.8)
    go = B.q(8, 0.0, 1.4)
    L = B.e(8) - B.s(8)
    eq = B.q(8, 0.40 * L, 0.7)
    op = B.q(8, 0.64 * L, 0.7)
    for k in range(4):
        cx = SLOT[k][0]
        # above: the curve with its starting points
        T = (cx + SMALL[k][0] * 0.62, 6.75, SMALL[k][1] * 0.62, SMALL[k][2] * 0.55)
        curve(ax, k, T, RANK[k], go * out, lw=2.2, lo=5.2, hi=8.25, halo=1)
        gen = GEN[k]
        for g in gen:
            glowdot(ax, *put(T, *g), GOLD, go * out, ms=11, r=2)
        # below: the function, shrunk from the big picture
        qx, qy = target(k)
        X = lerp(qx, cx + (qx - 8.0) * 0.235, go)
        Y = lerp(qy, 2.2 + (qy - 3.15) * 0.36, go)
        ax.plot([cx - 1.4, cx + 1.4], [2.2] * 2, color=GREY, lw=1.2, alpha=0.7 * go * out)
        ax.plot([cx] * 2, [0.95, 3.65], color=YELLOW, lw=1.2, alpha=0.6 * go * out)
        glow(ax, X, Y, RANK[k], out, lw=3.0, r=2)
        ax.text(cx, 4.45, '=', color=GREEN, fontsize=54, ha='center', va='center', alpha=eq * out)
        ax.text(cx - 0.75, 4.42, str(k), color=RANK[k], fontsize=36, ha='center', va='center', alpha=go * out)
        ax.text(cx + 0.75, 4.42, str(k), color=RANK[k], fontsize=36, ha='center', va='center', alpha=go * out)
        # the size of the first bend: the leading term, drawn over the function near the centre
        if op > 0:
            u, v = d['u'], d[f'L{k}']
            m = np.abs(u) < 0.34
            lead = [v[80], np.gradient(v, u)[80], 0, 0][k] if k < 2 else np.polyfit(u[np.abs(u) < 0.12], v[np.abs(u) < 0.12], 4)[4 - k]
            glow(ax, cx + u[m] * 7.6 * 0.235, 2.2 + 3.6 * 0.36 * lead * u[m] ** k, RED, op * out, lw=3.4, r=2, zorder=6)
    txt(ax, 8.0, 4.42, 'proved', eq * out, size=28, color=GREEN, ha='center')
    txt(ax, 8.0, 1.35, 'how steep: predicted,\nopen in general', op * out, size=23, color=RED, ha='center')


# ------------------------------------------------------------------------------------------------- beat 9: one place at a time

def handover(ax, t, B):
    """The clock grids of the primes, lit one after another, become the squares of one grid."""
    L = B.e(9) - B.s(9)
    a = B.q(9, 0.4, 0.8)
    m = B.q(9, 0.60 * L, 0.24 * L)                                       # clocks -> one sheet of squares
    ps = [5, 7, 11, 13, 17, 19]
    for i, p in enumerate(ps):
        w0, col, row = 3.0, i % 3, i // 3
        x0, y0 = lerp(2.15 + 4.35 * col, 3.8 + 2.8 * col, m), lerp(4.85 - 3.85 * row, 4.55 - 2.8 * row, m)
        w = lerp(w0, 2.8, m)
        lit = ease((B.u(9) - 0.5 - 0.33 * i) / 0.5)
        c = mix(RANK[3], BLUE, m)
        ax.add_patch(mp.Rectangle((x0, y0), w, w, fc=mix(c, BG, 0.88 - 0.1 * lit), ec=c, lw=1.8, alpha=a))
        for q in range(1, p):
            ax.plot([x0 + q * w / p] * 2, [y0, y0 + w], color=c, lw=0.6, alpha=0.30 * a * (1 - m))
            ax.plot([x0, x0 + w], [y0 + q * w / p] * 2, color=c, lw=0.6, alpha=0.30 * a * (1 - m))
        for x, y in solutions(3, p):
            glowdot(ax, x0 + (x + 0.5) * w / p, y0 + (y + 0.5) * w / p, GOLD, a * lit * (1 - m), ms=max(5, 11 * 5 / p), r=1)
        for q in range(1, 2):
            ax.plot([x0 + w / 2] * 2, [y0, y0 + w], color=c, lw=1.8, alpha=a * m)
            ax.plot([x0, x0 + w], [y0 + w / 2] * 2, color=c, lw=1.8, alpha=a * m)
        ax.text(x0 + w / 2, y0 + w + 0.28, str(p), color=GREY, fontsize=20, ha='center', va='center', alpha=a * lit * (1 - m))
        if m > 0:
            for sx in (0.25, 0.75):
                for sy in (0.25, 0.75):
                    th = 2 * math.pi * (0.35 * t + 0.13 * i + 0.3 * sx) + np.linspace(0, 1.55 * math.pi, 40)
                    r = 0.36
                    cx, cy = x0 + sx * w, y0 + sy * w
                    ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=GOLD, lw=2.2, alpha=0.9 * a * m, solid_capstyle='round')
